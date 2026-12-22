macro_rules! classes {
    ($($variant:ident $name:literal $token:literal $scope:literal $capture:literal $style:ident),* $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
        pub enum Class { $($variant),* }
        impl Class {
            pub const ALL: &[Class] = &[$(Class::$variant),*];
            pub fn name(self) -> &'static str { match self { $(Class::$variant => $name),* } }
            pub fn token_type(self) -> &'static str { match self { $(Class::$variant => $token),* } }
            pub fn scope(self) -> &'static str { match self { $(Class::$variant => $scope),* } }
            pub fn capture(self) -> &'static str { match self { $(Class::$variant => $capture),* } }
            pub fn style(self) -> Style { match self { $(Class::$variant => Style::$style),* } }
        }
    };
}
classes! {
    Keyword "keyword" "keyword" "keyword.control" "keyword" Word,
    Contract "contract" "contract" "keyword.other.contract" "keyword.directive" Contract,
    Receiver "self" "keyword" "variable.language.self" "variable.builtin" Word,
    Comment "comment" "comment" "comment" "comment" Comment,
    String "string" "string" "string.quoted.double" "string" Text,
    Char "char" "string" "string.quoted.single" "character" Text,
    Escape "escape" "" "constant.character.escape" "string.escape" Escape,
    Interpolation "interpolation" "" "punctuation.section.embedded" "punctuation.special" Escape,
    Format "format" "" "constant.other.placeholder" "string.special" Escape,
    Number "number" "number" "constant.numeric" "number" Number,
    Literal "literal" "keyword" "constant.language" "boolean" Number,
    Operator "operator" "operator" "keyword.operator" "operator" Plain,
    Punctuation "punctuation" "" "punctuation" "punctuation.delimiter" Plain,
    Label "label" "label" "entity.name.label" "label" Attribute,
    Attribute "attribute" "decorator" "entity.name.function.decorator" "attribute" Attribute,
    Type "type" "type" "entity.name.type" "type" Type,
    Primitive "primitive" "type" "support.type.primitive" "type.builtin" Type,
    TypeParam "type-parameter" "typeParameter" "entity.name.type.parameter" "type.parameter" TypeParam,
    Trait "trait" "interface" "entity.name.type.trait" "type.interface" Type,
    Effect "effect" "effect" "entity.name.type.effect" "type.effect" Effect,
    Error "error" "error" "entity.name.type.error" "type.error" Error,
    Variant "variant" "enumMember" "variable.other.enummember" "constructor" Constant,
    Function "function" "function" "entity.name.function" "function" Function,
    Method "method" "method" "entity.name.function.member" "function.method" Function,
    Macro "macro" "macro" "entity.name.function.macro" "function.macro" Macro,
    Constant "constant" "variable" "variable.other.constant" "constant" Constant,
    Variable "variable" "variable" "variable.other" "variable" Plain,
    Parameter "parameter" "parameter" "variable.parameter" "variable.parameter" Parameter,
    Field "field" "property" "variable.other.property" "variable.member" Field,
    Module "module" "namespace" "entity.name.namespace" "module" Module,
}

macro_rules! styles {
    ($($style:ident $ansi:literal $light:literal $dark:literal),* $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Style { $($style),* }
        impl Style {
            pub fn ansi(self) -> &'static str { match self { $(Style::$style => $ansi),* } }
            pub fn light(self) -> &'static str { match self { $(Style::$style => $light),* } }
            pub fn dark(self) -> &'static str { match self { $(Style::$style => $dark),* } }
        }
    };
}
styles! {
    Plain "" "#24292f" "#d8dee6",
    Word "35" "#8a2ba8" "#cf9bf0",
    Contract "1;36" "#0b6e78" "#5fd0d8",
    Comment "90" "#66707a" "#8a94a1",
    Text "32" "#1a7038" "#93d38a",
    Escape "1;33" "#8f5a00" "#efc46a",
    Number "33" "#9a4b00" "#f0a868",
    Attribute "33" "#7a5d00" "#d9c06c",
    Type "36" "#0a6a9c" "#73c7ec",
    TypeParam "36" "#3f6f94" "#a3cbe3",
    Effect "1;34" "#1f4fd1" "#8fb0ff",
    Error "31" "#b3261e" "#ff8f85",
    Function "34" "#2a55b8" "#86aef5",
    Macro "1;35" "#a3195b" "#f58fc0",
    Constant "33" "#8a4a12" "#e8b27d",
    Parameter "" "#5b4636" "#e2cdb8",
    Field "" "#3d4f63" "#b7c7d9",
    Module "" "#57606a" "#aab4c0",
}

macro_rules! modifiers {
    ($($name:ident $bit:literal $text:literal $token:literal),* $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Default, Debug, Hash)]
        pub struct Modifiers(pub u8);
        impl Modifiers {
            $(pub const $name: Modifiers = Modifiers(1 << $bit);)*
            pub const ALL: &[(Modifiers, &str, &str)] = &[$((Modifiers::$name, $text, $token)),*];
        }
    };
}
modifiers! {
    DECLARATION 0 "declaration" "declaration",
    MUTABLE 1 "mutable" "mutable",
    MOVED 2 "moved" "moved",
    READONLY 3 "readonly" "readonly",
    STD 4 "std" "defaultLibrary",
}
impl Modifiers {
    pub const NONE: Modifiers = Modifiers(0);
    pub fn has(self, other: Modifiers) -> bool {
        self.0 & other.0 == other.0
    }
    pub fn with(self, other: Modifiers) -> Modifiers {
        Modifiers(self.0 | other.0)
    }
    pub fn names(self) -> impl Iterator<Item = &'static str> {
        Modifiers::ALL.iter().filter(move |m| self.has(m.0)).map(|m| m.1)
    }
}
