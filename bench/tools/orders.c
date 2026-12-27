#include "yyjson.h"
#include <stdbool.h>

typedef struct { const char *sku, *name; uint32_t amount; double price; } Item;
typedef struct { const char *street, *town; double x, y; } Address;
typedef struct { uint64_t id; const char *customer, *email, *note; bool paid; Address address; Item *items; size_t len; } Order;

static yyjson_val *get(yyjson_val *of, const char *name) {
    yyjson_val *v = yyjson_obj_get(of, name);
    if (!v) fprintf(stderr, "%s is missing\n", name), exit(1);
    return v;
}

static Order read_order(yyjson_val *v) {
    yyjson_val *a = get(v, "address"), *items = get(v, "items"), *item;
    Order o = {yyjson_get_uint(get(v, "id")), yyjson_get_str(get(v, "customer")), yyjson_get_str(get(v, "email")), yyjson_get_str(get(v, "note")), yyjson_get_bool(get(v, "paid"))};
    o.address = (Address){yyjson_get_str(get(a, "street")), yyjson_get_str(get(a, "town")), yyjson_get_num(get(a, "x")), yyjson_get_num(get(a, "y"))};
    o.len = yyjson_arr_size(items);
    o.items = malloc(o.len * sizeof(Item));
    size_t i, n;
    yyjson_arr_foreach(items, i, n, item) o.items[i] = (Item){yyjson_get_str(get(item, "sku")), yyjson_get_str(get(item, "name")), yyjson_get_uint(get(item, "amount")), yyjson_get_num(get(item, "price"))};
    return o;
}

static yyjson_mut_val *write_order(yyjson_mut_doc *d, const Order *o) {
    yyjson_mut_val *v = yyjson_mut_obj(d), *address = yyjson_mut_obj(d), *items = yyjson_mut_arr(d);
    yyjson_mut_obj_add_uint(d, v, "id", o->id);
    yyjson_mut_obj_add_str(d, v, "customer", o->customer);
    yyjson_mut_obj_add_str(d, v, "email", o->email);
    yyjson_mut_obj_add_bool(d, v, "paid", o->paid);
    if (o->note) yyjson_mut_obj_add_str(d, v, "note", o->note);
    else yyjson_mut_obj_add_null(d, v, "note");
    yyjson_mut_obj_add_str(d, address, "street", o->address.street);
    yyjson_mut_obj_add_str(d, address, "town", o->address.town);
    yyjson_mut_obj_add_real(d, address, "x", o->address.x);
    yyjson_mut_obj_add_real(d, address, "y", o->address.y);
    yyjson_mut_obj_add_val(d, v, "address", address);
    for (size_t i = 0; i < o->len; i++) {
        yyjson_mut_val *item = yyjson_mut_arr_add_obj(d, items);
        yyjson_mut_obj_add_str(d, item, "sku", o->items[i].sku);
        yyjson_mut_obj_add_str(d, item, "name", o->items[i].name);
        yyjson_mut_obj_add_uint(d, item, "amount", o->items[i].amount);
        yyjson_mut_obj_add_real(d, item, "price", o->items[i].price);
    }
    yyjson_mut_obj_add_val(d, v, "items", items);
    return v;
}

int main(int argc, char **argv) {
    yyjson_read_err wrong;
    yyjson_doc *doc = yyjson_read_file(argv[1], 0, NULL, &wrong);
    if (!doc) return fprintf(stderr, "%s at %zu\n", wrong.msg, wrong.pos), 1;
    yyjson_val *all = yyjson_doc_get_root(doc), *v;
    size_t len = yyjson_arr_size(all), i, n;
    Order *orders = malloc(len * sizeof(Order));
    double open = 0;
    uint64_t sold = 0;
    yyjson_arr_foreach(all, i, n, v) orders[i] = read_order(v);
    for (i = 0; i < len; i++) {
        for (n = 0; n < orders[i].len; n++) {
            sold += orders[i].items[n].amount;
            if (!orders[i].paid) open += orders[i].items[n].amount * orders[i].items[n].price;
        }
        orders[i].paid = true;
    }
    yyjson_mut_doc *out = yyjson_mut_doc_new(NULL);
    yyjson_mut_val *list = yyjson_mut_arr(out);
    yyjson_mut_doc_set_root(out, list);
    for (i = 0; i < len; i++) yyjson_mut_arr_append(list, write_order(out, &orders[i]));
    size_t written;
    char *text = yyjson_mut_write(out, 0, &written);
    FILE *f = fopen(argv[2], "wb");
    if (!f || fwrite(text, 1, written, f) != written || fclose(f)) return perror(argv[2]), 1;
    printf("%zu orders, %lu sold, %.2f open, %zu bytes\n", len, sold, open, written);
}
