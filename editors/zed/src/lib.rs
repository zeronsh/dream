use zed_extension_api::{Command, Extension, LanguageServerId, Result, Worktree, register_extension, serde_json, settings::LspSettings};

const MISSING: &str = "the dream compiler is not on the PATH; put it there, or name it in the settings: \"lsp\": { \"dream\": { \"binary\": { \"path\": \"/path/to/dream\", \"arguments\": [\"lsp\"] } } }";

struct Dream;

impl Extension for Dream {
    fn new() -> Self {
        Dream
    }

    fn language_server_command(&mut self, server: &LanguageServerId, worktree: &Worktree) -> Result<Command> {
        let chosen = LspSettings::for_worktree(server.as_ref(), worktree).ok().and_then(|s| s.binary);
        let (path, args) = chosen.map_or((None, None), |b| (b.path, b.arguments));
        let command = path.or_else(|| worktree.which("dream")).ok_or(MISSING)?;
        Ok(Command { command, args: args.unwrap_or_else(|| vec!["lsp".into()]), env: worktree.shell_env() })
    }

    fn language_server_initialization_options(&mut self, server: &LanguageServerId, worktree: &Worktree) -> Result<Option<serde_json::Value>> {
        Ok(LspSettings::for_worktree(server.as_ref(), worktree).ok().and_then(|s| s.initialization_options))
    }
}

register_extension!(Dream);
