"use strict";

const fs = require("fs");
const os = require("os");
const path = require("path");
const vscode = require("vscode");
const { Client } = require("./client");

const LANGUAGE = "dream";
const SELECTOR = [{ language: LANGUAGE, scheme: "file" }, { language: LANGUAGE, scheme: "untitled" }];
const MOST_RESTARTS = 5;
const PROGRAM = process.platform === "win32" ? "dream.exe" : "dream";

let session;
let log;
let status;

const toPosition = (p) => new vscode.Position(p.line, p.character);
const toRange = (r) => new vscode.Range(toPosition(r.start), toPosition(r.end));
const fromPosition = (p) => ({ line: p.line, character: p.character });
const fromRange = (r) => ({ start: fromPosition(r.start), end: fromPosition(r.end) });
const toUri = (uri) => vscode.Uri.parse(uri, true);
const toLocation = (l) => new vscode.Location(toUri(l.uri ?? l.targetUri), toRange(l.range ?? l.targetSelectionRange));
const toEdits = (edits) => (edits ?? []).map((e) => new vscode.TextEdit(toRange(e.range), e.newText));
const isDream = (document) => document.languageId === LANGUAGE && ["file", "untitled"].includes(document.uri.scheme);

function isProgram(file) {
  try {
    fs.accessSync(file, fs.constants.X_OK);
    return fs.statSync(file).isFile();
  } catch {
    return false;
  }
}

function findCompiler() {
  const home = os.homedir();
  const chosen = vscode.workspace.getConfiguration("dream").get("path", "").trim().replace(/^~(?=\/|$)/, home);
  const folders = vscode.workspace.isTrusted ? (vscode.workspace.workspaceFolders ?? []).filter((f) => f.uri.scheme === "file").map((f) => f.uri.fsPath) : [];
  if (chosen) {
    const places = path.isAbsolute(chosen) ? [chosen] : folders.map((f) => path.join(f, chosen));
    return { file: places.find(isProgram), tried: [chosen] };
  }
  const built = folders.flatMap((f) => ["release", "fastrel"].map((profile) => path.join(f, "target", profile, PROGRAM)));
  const onPath = (process.env.PATH ?? "").split(path.delimiter).filter(Boolean).map((d) => path.join(d, PROGRAM));
  const usual = [path.join(home, ".cargo", "bin", PROGRAM), path.join(home, ".local", "bin", PROGRAM), "/opt/homebrew/bin/dream", "/usr/local/bin/dream"];
  return { file: [...built, ...onPath, ...usual].find(isProgram), tried: ["target/release in the workspace", "PATH", ...usual] };
}

function show(text, detail, severity = vscode.LanguageStatusSeverity.Information, command = undefined) {
  Object.assign(status, { text, detail, severity, command });
}

function toDiagnostic(d) {
  const out = new vscode.Diagnostic(toRange(d.range), d.message, d.severity - 1);
  out.code = d.code;
  out.source = d.source;
  out.tags = d.tags;
  out.relatedInformation = d.relatedInformation?.map((r) => new vscode.DiagnosticRelatedInformation(toLocation(r.location), r.message));
  return out;
}
const fromDiagnostic = (d) => ({ range: fromRange(d.range), message: d.message, severity: d.severity + 1, code: d.code, source: d.source });

function toWorkspaceEdit(edit) {
  const out = new vscode.WorkspaceEdit();
  for (const [uri, edits] of Object.entries(edit.changes ?? {})) out.set(toUri(uri), toEdits(edits));
  return out;
}

function toMarkdown(contents) {
  const parts = Array.isArray(contents) ? contents : [contents];
  return parts.map((c) => {
    if (typeof c === "string") return new vscode.MarkdownString(c);
    if (c.language) return new vscode.MarkdownString().appendCodeblock(c.value, c.language);
    return c.kind === "plaintext" ? new vscode.MarkdownString().appendText(c.value) : new vscode.MarkdownString(c.value);
  });
}

class Session {
  constructor(file, restarts) {
    this.file = file;
    this.restarts = restarts;
    this.started = Date.now();
    this.stopped = false;
    this.disposables = [vscode.languages.createDiagnosticCollection(LANGUAGE), new vscode.EventEmitter()];
    [this.diagnostics, this.recolor] = this.disposables;
    const folder = vscode.workspace.workspaceFolders?.find((f) => f.uri.scheme === "file")?.uri.fsPath;
    this.client = new Client(file, ["lsp"], { cwd: folder ?? os.homedir() }, {
      log: (text) => log.append(text),
      closed: (reason) => this.closed(reason),
      notification: (method, params) => this.notification(method, params),
      request: (method, params) => this.request(method, params),
    });
  }

  async start() {
    const folders = vscode.workspace.workspaceFolders ?? [];
    const answer = await this.client.request("initialize", {
      processId: process.pid,
      clientInfo: { name: vscode.env.appName, version: vscode.version },
      rootUri: folders[0]?.uri.toString() ?? null,
      workspaceFolders: folders.map((f) => ({ uri: f.uri.toString(), name: f.name })),
      capabilities: {
        general: { positionEncodings: ["utf-16"] },
        workspace: { semanticTokens: { refreshSupport: true }, didChangeWatchedFiles: { dynamicRegistration: true } },
        textDocument: {
          synchronization: { didSave: true },
          publishDiagnostics: { relatedInformation: true, versionSupport: true },
          documentSymbol: { hierarchicalDocumentSymbolSupport: true },
          hover: { contentFormat: ["markdown", "plaintext"] },
          completion: { completionItem: { documentationFormat: ["markdown", "plaintext"], snippetSupport: true } },
        },
      },
    });
    if (this.stopped) return;
    this.can = answer.capabilities;
    this.client.notify("initialized", {});
    const { workspace, languages } = vscode;
    this.keep(
      workspace.onDidOpenTextDocument((d) => this.open(d)),
      workspace.onDidChangeTextDocument((e) => this.change(e)),
      workspace.onDidCloseTextDocument((d) => this.close(d)),
      workspace.onDidSaveTextDocument((d) => isDream(d) && this.client.notify("textDocument/didSave", { textDocument: this.named(d) })),
    );
    workspace.textDocuments.forEach((d) => this.open(d));
    if (this.can.documentFormattingProvider) this.keep(languages.registerDocumentFormattingEditProvider(SELECTOR, this));
    if (this.can.documentRangeFormattingProvider) this.keep(languages.registerDocumentRangeFormattingEditProvider(SELECTOR, this));
    if (this.can.codeActionProvider) {
      const kinds = (this.can.codeActionProvider.codeActionKinds ?? []).map((k) => vscode.CodeActionKind.Empty.append(k));
      this.keep(languages.registerCodeActionsProvider(SELECTOR, this, { providedCodeActionKinds: kinds }));
    }
    if (this.can.hoverProvider) this.keep(languages.registerHoverProvider(SELECTOR, this));
    if (this.can.definitionProvider) this.keep(languages.registerDefinitionProvider(SELECTOR, this));
    if (this.can.referencesProvider) this.keep(languages.registerReferenceProvider(SELECTOR, this));
    if (this.can.documentHighlightProvider) this.keep(languages.registerDocumentHighlightProvider(SELECTOR, this));
    if (this.can.documentSymbolProvider) this.keep(languages.registerDocumentSymbolProvider(SELECTOR, this));
    if (this.can.completionProvider) this.keep(languages.registerCompletionItemProvider(SELECTOR, this, ...(this.can.completionProvider.triggerCharacters ?? [])));
    if (this.can.codeLensProvider) this.keep(languages.registerCodeLensProvider(SELECTOR, this));
    const tokens = this.can.semanticTokensProvider;
    if (tokens) {
      const legend = new vscode.SemanticTokensLegend(tokens.legend.tokenTypes, tokens.legend.tokenModifiers);
      this.onDidChangeSemanticTokens = this.recolor.event;
      this.keep(languages.registerDocumentSemanticTokensProvider(SELECTOR, this, legend));
    }
    show(`Dream ${answer.serverInfo?.version ?? ""}`.trim(), this.file);
    log.appendLine(`started ${this.file} lsp`);
  }

  keep(...disposables) {
    this.disposables.push(...disposables);
  }

  named(document) {
    return { uri: document.uri.toString() };
  }
  open(document) {
    if (!isDream(document)) return;
    this.client.notify("textDocument/didOpen", { textDocument: { ...this.named(document), languageId: LANGUAGE, version: document.version, text: document.getText() } });
  }
  change({ document, contentChanges }) {
    if (!isDream(document) || contentChanges.length === 0) return;
    const changes = contentChanges.map((c) => ({ range: fromRange(c.range), text: c.text }));
    this.client.notify("textDocument/didChange", { textDocument: { ...this.named(document), version: document.version }, contentChanges: changes });
  }
  close(document) {
    if (isDream(document)) this.client.notify("textDocument/didClose", { textDocument: this.named(document) });
  }

  notification(method, params) {
    if (method === "textDocument/publishDiagnostics") {
      this.diagnostics.set(toUri(params.uri), params.diagnostics.map(toDiagnostic));
    } else if (method === "window/logMessage") {
      log.appendLine(params.message);
    } else if (method === "window/showMessage") {
      log.appendLine(params.message);
      const tell = params.type === 1 ? vscode.window.showErrorMessage : vscode.window.showInformationMessage;
      tell(params.message.split("\n").slice(0, 4).join("\n"), "Show all").then((answer) => answer && log.show(true));
    }
  }
  request(method, params) {
    if (method === "workspace/semanticTokens/refresh") this.recolor.fire();
    if (method === "client/registerCapability") params.registrations.forEach((r) => this.watch(r));
    return null;
  }
  watch({ method, registerOptions }) {
    if (method !== "workspace/didChangeWatchedFiles") return;
    for (const { globPattern } of registerOptions.watchers) {
      const watcher = vscode.workspace.createFileSystemWatcher(globPattern);
      const tell = (type) => (uri) => this.client.notify("workspace/didChangeWatchedFiles", { changes: [{ uri: uri.toString(), type }] });
      this.keep(watcher, watcher.onDidCreate(tell(1)), watcher.onDidChange(tell(2)), watcher.onDidDelete(tell(3)));
    }
  }

  async ask(method, params, cancellation) {
    try {
      return await this.client.request(method, params, cancellation);
    } catch (error) {
      if (error.code === undefined || error.code === -32803) log.appendLine(`${method}: ${error.message}`);
      return null;
    }
  }
  at(document, position) {
    return { textDocument: this.named(document), position: fromPosition(position) };
  }

  async provideDocumentFormattingEdits(document, options, cancellation) {
    return toEdits(await this.ask("textDocument/formatting", { textDocument: this.named(document), options }, cancellation));
  }
  async provideDocumentRangeFormattingEdits(document, range, options, cancellation) {
    return toEdits(await this.ask("textDocument/rangeFormatting", { textDocument: this.named(document), range: fromRange(range), options }, cancellation));
  }
  async provideDocumentSemanticTokens(document, cancellation) {
    const answer = await this.ask("textDocument/semanticTokens/full", { textDocument: this.named(document) }, cancellation);
    if (!answer) throw new vscode.CancellationError();
    return new vscode.SemanticTokens(Uint32Array.from(answer.data), answer.resultId);
  }
  async provideCodeActions(document, range, context, cancellation) {
    const only = context.only ? [context.only.value] : undefined;
    const answer = await this.ask("textDocument/codeAction", { textDocument: this.named(document), range: fromRange(range), context: { diagnostics: context.diagnostics.map(fromDiagnostic), only } }, cancellation);
    return (answer ?? []).map((a) => {
      const out = new vscode.CodeAction(a.title, vscode.CodeActionKind.Empty.append(a.kind));
      out.edit = toWorkspaceEdit(a.edit);
      out.isPreferred = a.isPreferred;
      const about = (a.diagnostics ?? []).map((d) => JSON.stringify([d.range, d.message]));
      out.diagnostics = context.diagnostics.filter((d) => about.includes(JSON.stringify([fromRange(d.range), d.message])));
      return out;
    });
  }
  async provideHover(document, position, cancellation) {
    const answer = await this.ask("textDocument/hover", this.at(document, position), cancellation);
    return answer && new vscode.Hover(toMarkdown(answer.contents), answer.range && toRange(answer.range));
  }
  async provideDefinition(document, position, cancellation) {
    const answer = await this.ask("textDocument/definition", this.at(document, position), cancellation);
    return answer && [answer].flat().map(toLocation);
  }
  async provideReferences(document, position, context, cancellation) {
    const answer = await this.ask("textDocument/references", { ...this.at(document, position), context }, cancellation);
    return (answer ?? []).map(toLocation);
  }
  async provideDocumentSymbols(document, cancellation) {
    const answer = await this.ask("textDocument/documentSymbol", { textDocument: this.named(document) }, cancellation);
    const convert = (s) => {
      const out = new vscode.DocumentSymbol(s.name, "", s.kind - 1, toRange(s.range), toRange(s.selectionRange));
      out.children = (s.children ?? []).map(convert);
      return out;
    };
    return (answer ?? []).map(convert);
  }
  async provideCodeLenses(document, cancellation) {
    const answer = await this.ask("textDocument/codeLens", { textDocument: this.named(document) }, cancellation);
    return (answer ?? []).map((l) => new vscode.CodeLens(toRange(l.range), l.command));
  }
  async run(...given) {
    await vscode.window.activeTextEditor?.document.save();
    const title = given[2] === "run" ? "running tests" : given[2];
    const work = () => this.ask("workspace/executeCommand", { command: "dream.test", arguments: given });
    return vscode.window.withProgress({ location: vscode.ProgressLocation.Window, title: `Dream: ${title}` }, work);
  }
  async provideDocumentHighlights(document, position, cancellation) {
    const answer = await this.ask("textDocument/documentHighlight", this.at(document, position), cancellation);
    return (answer ?? []).map((h) => new vscode.DocumentHighlight(toRange(h.range)));
  }
  async provideCompletionItems(document, position, cancellation) {
    const answer = await this.ask("textDocument/completion", this.at(document, position), cancellation);
    return (Array.isArray(answer) ? answer : answer?.items ?? []).map((item) => {
      const out = new vscode.CompletionItem(item.label, item.kind === undefined ? undefined : item.kind - 1);
      out.detail = item.detail;
      out.documentation = item.documentation && toMarkdown(item.documentation)[0];
      out.sortText = item.sortText;
      out.filterText = item.filterText;
      const text = item.textEdit?.newText ?? item.insertText ?? item.label;
      out.insertText = item.insertTextFormat === 2 ? new vscode.SnippetString(text) : text;
      if (item.textEdit) out.range = toRange(item.textEdit.range);
      out.additionalTextEdits = item.additionalTextEdits && toEdits(item.additionalTextEdits);
      return out;
    });
  }

  closed(reason) {
    this.dispose();
    if (this.stopped) return;
    this.stopped = true;
    const lasted = Date.now() - this.started > 60_000;
    const restarts = lasted ? 1 : this.restarts + 1;
    log.appendLine(`the language server stopped: ${reason}`);
    if (restarts > MOST_RESTARTS) {
      show("Dream stopped", "the language server ends again and again; its output is in the log", vscode.LanguageStatusSeverity.Error, { command: "dream.restart", title: "Restart" });
      return;
    }
    setTimeout(() => session === this && begin(restarts), 200 * restarts);
  }
  dispose() {
    this.disposables.splice(0).forEach((d) => d.dispose());
  }
  async stop() {
    this.stopped = true;
    this.dispose();
    await this.client.stop();
  }
}

function begin(restarts = 0) {
  const { file, tried } = findCompiler();
  if (!file) {
    session = undefined;
    log.appendLine(`the dream compiler was not found; tried: ${tried.join(", ")}`);
    show("dream not found", "colors work; errors and formatting need the compiler", vscode.LanguageStatusSeverity.Warning, {
      command: "workbench.action.openSettings",
      title: "Set its path",
      arguments: ["dream.path"],
    });
    return;
  }
  const mine = new Session(file, restarts);
  session = mine;
  mine.start().catch((error) => log.appendLine(`the language server could not start: ${error.message}`));
}

async function restart() {
  const old = session;
  session = undefined;
  await old?.stop();
  begin();
}

function activate(context) {
  log = vscode.window.createOutputChannel("Dream");
  status = vscode.languages.createLanguageStatusItem("dream.server", SELECTOR);
  status.name = "Dream";
  context.subscriptions.push(
    log,
    status,
    vscode.commands.registerCommand("dream.restart", restart),
    vscode.commands.registerCommand("dream.test", (...given) => session?.run(...given)),
    vscode.workspace.onDidChangeConfiguration((e) => e.affectsConfiguration("dream.path") && restart()),
  );
  begin();
}

async function deactivate() {
  await session?.stop();
}

module.exports = { activate, deactivate };
