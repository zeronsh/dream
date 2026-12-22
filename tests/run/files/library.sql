create table books (
    id integer not null,
    title text not null,
    pages integer not null,
    lent_to text
);

create table readers (
    name text not null,
    since integer
);
