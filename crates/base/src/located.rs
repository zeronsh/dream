use std::borrow::Cow;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub const PROJECT_LIES_AT: &str = "DREAM_PROJECT_LIES_AT";

fn from_elsewhere() -> Option<&'static Path> {
    static PROJECT: OnceLock<Option<PathBuf>> = OnceLock::new();
    PROJECT.get_or_init(|| std::env::var_os(PROJECT_LIES_AT).map(PathBuf::from).filter(|p| p.is_absolute())).as_deref()
}

pub fn project() -> Option<PathBuf> {
    from_elsewhere().map(Path::to_owned).or_else(|| std::env::current_dir().ok())
}

pub trait Located {
    fn located(&self) -> Cow<'_, Path>;
}
impl Located for Path {
    fn located(&self) -> Cow<'_, Path> {
        match from_elsewhere() {
            Some(project) if self.is_relative() && !self.as_os_str().is_empty() => Cow::Owned(project.join(self)),
            _ => Cow::Borrowed(self),
        }
    }
}
