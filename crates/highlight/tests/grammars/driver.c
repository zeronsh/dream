#include PARSER
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  TSSymbol symbol, alias;
  TSFieldId field;
  bool extra;
  uint32_t start, end, first, count;
} Node;

typedef struct {
  TSLexer lexer;
  const char *text;
  uint32_t at, size, width, start, end;
} Input;

static const TSLanguage *language;
static Node *nodes;
static uint32_t node_count, node_room;
static uint32_t *children;
static uint32_t child_count, child_room;

static void look(Input *in) {
  const unsigned char *p = (const unsigned char *)in->text + in->at;
  if (in->at >= in->size) {
    in->lexer.lookahead = 0;
    in->width = 0;
    return;
  }
  in->width = p[0] < 0x80 ? 1 : p[0] < 0xe0 ? 2 : p[0] < 0xf0 ? 3 : 4;
  int32_t c = in->width == 1 ? p[0] : p[0] & (0x7f >> in->width);
  for (uint32_t i = 1; i < in->width; i++) c = c << 6 | (p[i] & 0x3f);
  in->lexer.lookahead = c;
}
static void advance(TSLexer *lexer, bool skip) {
  Input *in = (Input *)lexer;
  in->at += in->width;
  if (skip) in->start = in->at;
  look(in);
}
static void mark_end(TSLexer *lexer) { ((Input *)lexer)->end = ((Input *)lexer)->at; }
static uint32_t column(TSLexer *lexer) { return (void)lexer, 0; }
static bool at_range(const TSLexer *lexer) { return (void)lexer, false; }
static bool at_end(const TSLexer *lexer) { return ((const Input *)lexer)->at >= ((const Input *)lexer)->size; }

static uint16_t entry(TSStateId state, TSSymbol symbol) {
  if (state < language->large_state_count) return language->parse_table[state * language->symbol_count + symbol];
  const uint16_t *data = &language->small_parse_table[language->small_parse_table_map[state - language->large_state_count]];
  uint16_t groups = *data++;
  while (groups--) {
    uint16_t value = *data++, count = *data++;
    while (count--) if (*data++ == symbol) return value;
  }
  return 0;
}

static bool next_token(Input *in, uint32_t from, TSStateId state, TSSymbol *symbol) {
  in->at = in->start = in->end = from;
  look(in);
  if (!language->lex_fn(&in->lexer, ((const TSLexMode *)language->lex_modes)[state].lex_state)) return false;
  *symbol = in->lexer.result_symbol;
  if (*symbol != language->keyword_capture_token || !language->keyword_lex_fn) return true;
  uint32_t start = in->start, end = in->end;
  in->at = start;
  look(in);
  if (language->keyword_lex_fn(&in->lexer, 0) && in->end == end && entry(state, in->lexer.result_symbol)) *symbol = in->lexer.result_symbol;
  in->start = start;
  in->end = end;
  return true;
}

static uint32_t add_node(Node n) {
  if (node_count == node_room) nodes = realloc(nodes, (node_room = node_room * 2 + 1024) * sizeof *nodes);
  nodes[node_count] = n;
  return node_count++;
}

static bool parse(Input *in, uint32_t *root, uint32_t *problem) {
  uint32_t room = 1 << 20, depth = 0, at = 0;
  TSStateId *states = malloc(room * sizeof *states);
  uint32_t *stack = malloc(room * sizeof *stack);
  states[0] = 1;
  node_count = child_count = 0;
  bool have = false, accepted = false;
  TSSymbol symbol = 0;
  for (;;) {
    TSStateId state = states[depth];
    if (!have) {
      if (!next_token(in, at, state, &symbol)) break;
      have = true;
    }
    uint16_t index = entry(state, symbol);
    if (!index) break;
    const TSParseActionEntry *actions = &language->parse_actions[index];
    if (actions->entry.count == 0) break;
    uint32_t last = actions->entry.count;
    while (last > 1 && actions[last].action.type == TSParseActionTypeShift && actions[last].action.shift.repetition) last--;
    TSParseAction action = actions[last].action;
    if (action.type == TSParseActionTypeAccept) {
      accepted = true;
      break;
    }
    if (depth + 1 >= room) break;
    if (action.type == TSParseActionTypeShift) {
      stack[depth] = add_node((Node){.symbol = symbol, .start = in->start, .end = in->end, .extra = action.shift.extra});
      states[++depth] = action.shift.extra ? state : action.shift.state;
      at = in->end;
      have = false;
      continue;
    }
    if (action.type != TSParseActionTypeReduce) break;
    uint32_t from = depth;
    for (uint32_t left = action.reduce.child_count; left; from--) left -= !nodes[stack[from - 1]].extra;
    uint32_t count = depth - from;
    if (child_count + count > child_room) children = realloc(children, (child_room = child_room * 2 + count + 1024) * sizeof *children);
    Node n = {.symbol = action.reduce.symbol, .first = child_count, .count = count};
    n.start = count ? nodes[stack[from]].start : at;
    n.end = count ? nodes[stack[depth - 1]].end : at;
    for (uint32_t i = 0, k = 0; i < count; i++) {
      Node *c = &nodes[stack[from + i]];
      children[child_count++] = stack[from + i];
      if (c->extra) continue;
      uint16_t production = action.reduce.production_id;
      if (production && language->max_alias_sequence_length) c->alias = language->alias_sequences[production * language->max_alias_sequence_length + k];
      if (production && language->field_count) {
        TSMapSlice slice = language->field_map_slices[production];
        for (uint32_t f = slice.index; f < slice.index + slice.length; f++)
          if (language->field_map_entries[f].child_index == k && !language->field_map_entries[f].inherited) c->field = language->field_map_entries[f].field_id;
      }
      k++;
    }
    depth = from;
    TSStateId next = entry(states[depth], n.symbol);
    stack[depth] = add_node(n);
    states[++depth] = next;
  }
  *root = accepted ? stack[depth - 1] : 0;
  *problem = in->start;
  free(states);
  free(stack);
  return accepted;
}

static void show(uint32_t id, const char *parent, TSFieldId field) {
  Node *n = &nodes[id];
  if (n->field) field = n->field;
  TSSymbol symbol = n->alias ? n->alias : n->symbol;
  bool visible = language->symbol_metadata[symbol].visible;
  const char *name = language->symbol_names[symbol];
  if (n->symbol < language->token_count) {
    printf("%u %u %s %s %s\n", n->start, n->end, visible ? name : "_", parent, field ? language->field_names[field] : "-");
    return;
  }
  const char *kind = visible ? strstr(name, "_declaration") : 0;
  if (kind || (visible && !strcmp(name, "impl_block"))) printf("%u %u #%s - -\n", n->start, n->end, name);
  for (uint32_t i = 0; i < n->count; i++) show(children[n->first + i], visible ? name : parent, visible ? 0 : field);
}

int main(void) {
  language = tree_sitter_dream();
  char path[4096];
  while (fgets(path, sizeof path, stdin)) {
    path[strcspn(path, "\n")] = 0;
    FILE *f = fopen(path, "rb");
    if (!f) return 1;
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    rewind(f);
    char *text = calloc(size + 1, 1);
    if (fread(text, 1, size, f) != (size_t)size) return 1;
    fclose(f);
    Input in = {.lexer = {.advance = advance, .mark_end = mark_end, .get_column = column, .is_at_included_range_start = at_range, .eof = at_end}, .text = text, .size = size};
    uint32_t root, problem;
    if (parse(&in, &root, &problem)) {
      printf("@@ ok\n");
      show(root, "-", 0);
    } else {
      printf("@@ %u\n", problem);
    }
    free(text);
  }
  return 0;
}
