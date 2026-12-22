pub struct Topic {
    pub code: &'static str,
    pub title: &'static str,
    pub text: &'static str,
    pub wrong: Option<&'static str>,
    pub right: Option<&'static str>,
}

pub const CHAPTERS: &[(&str, &str)] = &[("00", "syntax"), ("01", "names"), ("02", "types"), ("03", "effects, errors and compile-time code"), ("05", "ownership"), ("07", "contracts"), ("09", "building")];

pub const TOPICS: &[Topic] = &[];
