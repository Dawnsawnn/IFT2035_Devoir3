:- use_module(library(charsio)).
:- use_module(library(dif)).
:- use_module(library(ordsets)).
:- use_module(library(reif)).
:- use_module(library(lists)).

%%%
% notmember(Value, List):
%   `Value` est différent de tous les éléments de la liste `List`.

notmember(_, []).
notmember(Elem, [Head|Rest]) :-
    dif(Elem, Head),
    notmember(Elem, Rest).

%%%
% assoc_key_value(Assoc, Key, Value):
%   La paire `Key-Value` est l’un des éléments du dictionnaire `Assoc`,
%   représenté comme une liste de paires.

assoc_key_value([First-Second|Rest], Key, Value) :-
    if_(Key = First,
        Value = Second,
        assoc_key_value(Rest, Key, Value)).

%%%
% name_fresh_vars(Name, Fresh, Vars):
%   `Fresh` est un nom de variable qui n’est pas présent dans la liste de noms `Vars`
%   et qui est obtenu à partir du nom original `Name`.

name_fresh_vars(Name, Fresh, Vars) :-
    name_prefix(Name, Fresh),
    notmember(Fresh, Vars),
    !.

name_prefix(Name, Name).
name_prefix(Name, ['_'|Mid]) :- name_prefix(Name, Mid).

%%%%%%%%%%
% TYPAGE %
%%%%%%%%%%

%%%
% type_freevars(Type, Vars):
%   `Vars` contient la liste des noms de variables libres
%   dans l’expression de type `Type`.

% SUPPRIMER LA LIGNE SUIVANTE ET COMPLÉTER
type_freevars(var(T), [T]) :- !.
type_freevars(arrow(A,B), Vars) :-
    type_freevars(A, VA),
    type_freevars(B, VB),
    ord_union(VA, VB, Vars).
type_freevars(forall(T, Body), Vars) :-
    type_freevars(Body, V0),
    ord_subtract(V0, [T], Vars).


%%%
% env_type(TypeVarEnv, Type):
%   `Type` est une expression de type bien formée dans l’environnement
%   `TypeVarEnv` (une liste de noms de variables de types)

% SUPPRIMER LA LIGNE SUIVANTE ET COMPLÉTER
env_type(Delta, var(T)) :-
    member(T, Delta), !.

env_type(Delta, arrow(A,B)) :-
    env_type(Delta, A),
    env_type(Delta, B).

env_type(Delta, forall(T, Body)) :-
    env_type([T|Delta], Body).


%%%
% type_subst(Type, Search, Replace, Subst):
%   `Subst` est l’expression de type obtenue à partir de `Type` en remplaçant chaque
%   occurrence de `var(Search)` par `Replace`, en faisant de l’α-renommage pour éviter
%   la capture des variables libres de `Replace`.

% SUPPRIMER LA LIGNE SUIVANTE ET COMPLÉTER

% variable
type_subst(var(T), S, R, Result) :-
    (T = S -> Result = R ; Result = var(T)), !.

% flèche
type_subst(arrow(A,B), S,R, arrow(A2,B2)) :-
    type_subst(A,S,R,A2),
    type_subst(B,S,R,B2).

% forall : cas où Search est lié → pas de substitution
type_subst(forall(T, Body), T, _, forall(T, Body)) :- !.

% forall : possible capture → alpha-renommage si nécessaire
type_subst(forall(T, Body), S, R, forall(T2, Body2)) :-
    type_freevars(R, FV_R),
    ( ord_memberchk(T, FV_R) ->
        type_freevars(Body, FV_B),
        ord_union(FV_R, FV_B, All),
        name_fresh_vars(T, Fresh, All),
        type_subst(Body, T, var(Fresh), BodyRenamed),
        T1 = Fresh,
        Body1 = BodyRenamed
    ;   T1 = T,
        Body1 = Body
    ),
    type_subst(Body1, S, R, Body2),
    T2 = T1.


%%%
% type_equiv(Type1, Type2):
%   Les types `Type1` et `Type2` sont égaux à un ou plusieurs α-renommage près.

% SUPPRIMER LA LIGNE SUIVANTE ET COMPLÉTER

type_equiv(T1, T2) :- type_equiv(T1, T2, []).

% variable
type_equiv(var(X), var(Y), Env) :-
    ( member(X-Y0, Env) -> Y = Y0
    ; member(_-Y, Env)  -> fail
    ; X = Y
    ).

% flèches
type_equiv(arrow(A1,B1), arrow(A2,B2), Env) :-
    type_equiv(A1,A2,Env),
    type_equiv(B1,B2,Env).

% forall
type_equiv(forall(T1, B1), forall(T2, B2), Env) :-
    type_equiv(B1, B2, [T1-T2 | Env]).


%%%
% env_expr_type(TypeVarEnv, TypeEnv, Expr, Type):
%   `Expr` est une expression bien formée du type `Type` dans l’environnement
%   `TypeVarEnv` (une liste de noms de variables de types) et dans l’environnement
%   `TypeEnv` (un dictionnaire associant chaque variable d’expression à son type).

% SUPPRIMER LA LIGNE SUIVANTE ET COMPLÉTER

% variable
env_expr_type(_, Gamma, var(X), T) :-
    assoc_key_value(Gamma, X, T).

% lambda
env_expr_type(Delta, Gamma, lambda(X,Tau,Body), arrow(Tau, TB)) :-
    env_type(Delta, Tau),
    env_expr_type(Delta, [X-Tau|Gamma], Body, TB).

% application
env_expr_type(Delta, Gamma, apply(E1,E2), TR) :-
    env_expr_type(Delta, Gamma, E1, arrow(TA, TR)),
    env_expr_type(Delta, Gamma, E2, TA2),
    type_equiv(TA, TA2).

% polymorphe
env_expr_type(Delta, Gamma, poly(A,Expr), forall(A, TBody)) :-
    env_expr_type([A|Delta], Gamma, Expr, TBody).

% spécialisation
env_expr_type(Delta, Gamma, spec(E,Tau), T2) :-
    env_expr_type(Delta, Gamma, E, forall(A, Body)),
    env_type(Delta, Tau),
    type_subst(Body, A, Tau, T2).


%%%%%%%%%%%%%%
% ÉVALUATION %
%%%%%%%%%%%%%%

%%%
% expr_freevars(Expr, Vars):
%   `Vars` contient la liste des noms de variables libres
%   dans l’expression de valeur `Expr`.

% SUPPRIMER LA LIGNE SUIVANTE ET COMPLÉTER

expr_freevars(var(X), [X]) :- !.

expr_freevars(lambda(X,_,Body), Vars) :-
    expr_freevars(Body, V0),
    ord_subtract(V0, [X], Vars).

expr_freevars(apply(E1,E2), Vars) :-
    expr_freevars(E1,V1),
    expr_freevars(E2,V2),
    ord_union(V1,V2,Vars).

expr_freevars(poly(_,Body), Vars) :-
    expr_freevars(Body, Vars).

expr_freevars(spec(E,_), Vars) :-
    expr_freevars(E, Vars).


%%%
% expr_subst(Expr, Search, Replace, Subst):
%   `Subst` est l’expression de valeur obtenue à partir de `Expr` en remplaçant chaque
%   occurrence de `var(Search)` par `Replace`, en faisant de l’α-renommage pour éviter
%   la capture des variables libres de `Replace`.

% SUPPRIMER LA LIGNE SUIVANTE ET COMPLÉTER

% variable
expr_subst(var(X), S, R, Out) :-
    (X = S -> Out = R ; Out = var(X)), !.

% application
expr_subst(apply(E1,E2), S,R, apply(E1s, E2s)) :-
    expr_subst(E1,S,R,E1s),
    expr_subst(E2,S,R,E2s).

% polymorphe
expr_subst(poly(A,Body), S,R, poly(A,Body2)) :-
    expr_subst(Body,S,R,Body2).

% spécialisation
expr_subst(spec(E,T), S,R, spec(E2,T)) :-
    expr_subst(E,S,R,E2).

% lambda abstraction
expr_subst(lambda(X,T,Body), S, R, lambda(X2,T,BodyOut)) :-
    ( X = S -> X2 = X, BodyOut = Body;
            expr_freevars(R, FV_R),
        (   ord_memberchk(X, FV_R) ->
            expr_freevars(Body, FV_B),
            ord_union(FV_R, FV_B, All),
            name_fresh_vars(X, Fresh, All),
            expr_subst(Body, X, var(Fresh), Body2),
            X1 = Fresh,
            Body1 = Body2
        ;   X1 = X,
            Body1 = Body
        ),
        expr_subst(Body1, S,R, BodyOut),
        X2 = X1
    ).


%%%
% env_expr_reduce(ValueEnv, Expr, Value)
%   `Value` est la valeur obtenue en réduisant le plus possible l’expression `Expr`
%   dans l’environnement `ValueEnv` (un dictionnaire associant chaque variable
%   d’expression à sa valeur)

env_expr_reduce(ValueEnv, var(Var), Value) :-
    assoc_key_value(ValueEnv, Var, Value), !.

env_expr_reduce(_, var(Var), var(Var)).

env_expr_reduce(ValueEnv, apply(Left, Right), Res) :-
    env_expr_reduce(ValueEnv, Left, LeftRed),
    if_(LeftRed = lambda(Var, _, Body),
        (
            expr_subst(Body, Var, Right, Subst),
            env_expr_reduce(ValueEnv, Subst, Res)
        ),
        (
            env_expr_reduce(ValueEnv, Right, RightRed),
            Res = apply(LeftRed, RightRed)
        )
    ).

env_expr_reduce(ValueEnv, lambda(Var, Type, Body), lambda(Var, Type, BodyRed)) :-
    env_expr_reduce(ValueEnv, Body, BodyRed).

env_expr_reduce(ValueEnv, spec(Poly, _), Res) :- env_expr_reduce(ValueEnv, Poly, Res).

env_expr_reduce(ValueEnv, poly(_, Body), Res) :- env_expr_reduce(ValueEnv, Body, Res).

%%%%%%%%%%%
% SYNTAXE %
%%%%%%%%%%%

%%%
% var_ast(var(Name)):
%   `var(Name)` est une variable.

var_ast(var([Char])) --> [Char], {char_type(Char, alnum)}.
var_ast(var([Char|Rest])) --> [Char], {char_type(Char, alnum)}, var_ast(var(Rest)).

%%%
% spaces: Suite d’espaces potentiellement vide.

spaces --> [].
spaces --> " ", spaces.

%%%
% expr_ast(Ast, Expr, []):
%   `Expr` est une expression syntaxiquement correcte dont l’arbre
%   de syntaxe abstrait est `Ast`.

expr_ast(Ast) --> lambda_ast(Ast).
expr_ast(Ast) --> poly_ast(Ast).
expr_ast(Ast) --> apply_ast(Ast).
expr_ast(Ast) --> var_ast(Ast).

lambda_ast(lambda(Var, Type, Body)) -->
    "lambda ", spaces,
    var_ast(var(Var)),
    spaces, ":", spaces,
    type_ast(Type),
    spaces, ".", spaces,
    expr_ast(Body).

poly_ast(poly(TypeVar, Body)) -->
    "poly ", spaces,
    var_ast(var(TypeVar)),
    spaces, ".", spaces,
    expr_ast(Body).

elem_tree_left(Elem, apply(Left, Right), apply(LeftTr, Right)) :-
    elem_tree_left(Elem, Left, LeftTr).

elem_tree_left(Elem, spec(Left, Right), spec(LeftTr, Right)) :-
    elem_tree_left(Elem, Left, LeftTr).

elem_tree_left(Elem, expr(Var), apply(Elem, Var)).
elem_tree_left(Elem, type(Var), spec(Elem, Var)).

apply_ast(Ast) -->
    {(nonvar(Ast) -> elem_tree_left(Fun, Rest, Ast)); true},
    apply_item_ast(expr(Fun)), apply_tail_ast(Rest),
    {elem_tree_left(Fun, Rest, Ast)}.

apply_tail_ast(Ast) -->
    {(nonvar(Ast) -> elem_tree_left(Fun, Rest, Ast)); true},
    " ", spaces, apply_item_ast(Fun), apply_tail_ast(Rest),
    {elem_tree_left(Fun, Rest, Ast)}.

apply_tail_ast(Arg) -->
    " ", spaces, apply_item_ast(Arg).

apply_item_ast(expr(Ast)) --> "(", lambda_ast(Ast), ")".
apply_item_ast(expr(Ast)) --> "(", apply_ast(Ast), ")".
apply_item_ast(expr(Ast)) --> "(", poly_ast(Ast), ")".
apply_item_ast(type(Ast)) --> "[", type_ast(Ast), "]".
apply_item_ast(expr(Ast)) --> var_ast(Ast).

%%%
% type_ast(Ast, Expr, []):
%   `Expr` est une expression de type syntaxiquement correcte dont l’arbre
%   de syntaxe abstrait est `Ast`.

type_ast(Ast) --> forall_ast(Ast).
type_ast(Ast) --> arrow_ast(Ast).
type_ast(Ast) --> var_ast(Ast).

forall_ast(forall(TypeVar, Type)) -->
    "forall ", spaces,
    var_ast(var(TypeVar)),
    spaces, ".", spaces,
    type_ast(Type).

arrow_ast(arrow(Left, Right)) -->
    termtype_ast(Left),
    spaces, "->", spaces,
    type_ast(Right).

termtype_ast(Ast) --> "(", forall_ast(Ast), ")".
termtype_ast(Ast) --> "(", arrow_ast(Ast), ")".
termtype_ast(Ast) --> var_ast(Ast).

%%%%%%%%%%%%
% TOPLEVEL %
%%%%%%%%%%%%

%%%
% type_ast_print(Type):
%   Affiche sur la sortie standard une représentation de l’expression de type `Type`

type_ast_print(Type) :-
    type_ast(Type, Str, []), !,
    format("  Type: ~s\n", [Str]).

%%%
% expr_ast_print(Expr):
%   Affiche sur la sortie standard une représentation de la valeur `Expr`

expr_ast_print(Expr) :-
    expr_ast(Expr, Str, []), !,
    format("Valeur: ~s\n", [Str]).

%%%
% eval_expr(TypeEnv, ValueEnv, Expr, Type, Value):
%   Tente de typer et d’évaluer l’expression `Expr` pour obtenir son type `Type` et sa
%   valeur `Value` dans l’environnement de valeur `ValueEnv` et de type `TypeEnv`. Affiche
%   le résultat ou l’erreur sur la sortie standard.

eval_expr(TypeEnv, ValueEnv, Expr, Type, Value) :-
    env_expr_type([], TypeEnv, Expr, Type) ->
        type_ast_print(Type),
        (
            env_expr_reduce(ValueEnv, Expr, Value) -> expr_ast_print(Value)
          ; format("Valeur: [Erreur]\n", []), fail
        )
  ; format("  Type: [Erreur]\n", []), fail.

%%%
% assign_name_ast(Name, Expr, Line, []):
%   Lit une expression de la forme `Name = Expr` dans la chaîne de caractères `Line`.

assign_name_ast(Name, Expr) -->
    var_ast(var(Name)),
    spaces, "=", spaces,
    expr_ast(Expr).

%%%
% toplevel(TypeEnv, ValueEnv):
%   Boucle du toplevel avec l’environnement de type `TypeEnv` et de valeur `ValueEnv`.

toplevel(TypeEnv, ValueEnv) :-
    format("> ", []),
    flush_output,
    get_line_to_chars(user_input, FullLine, ""),
    append(Input, "\n", FullLine),
    (
        Input = "" -> halt
      ; (expr_ast(Expr, Input, []),
            (eval_expr(TypeEnv, ValueEnv, Expr, _, _) ; true),
            NewTypeEnv = TypeEnv,
            NewValueEnv = ValueEnv)
      ; (assign_name_ast(Name, Expr, Input, []),
            (
                (eval_expr(TypeEnv, ValueEnv, Expr, Type, Value),
                    NewTypeEnv = [Name-Type|TypeEnv],
                    NewValueEnv = [Name-Value|ValueEnv])
              ; (NewTypeEnv = TypeEnv, NewValueEnv = ValueEnv)
            ))
      ; (format("[Syntaxe invalide]\n", []),
            NewTypeEnv = TypeEnv, NewValueEnv = ValueEnv)
    ),
    format("\n", []),
    toplevel(NewTypeEnv, NewValueEnv).

main :-
    format("Girard (donnez une entrée vide pour quitter)\n", []),
    catch(
        toplevel([], []),
        Exception,
        (loader:write_error(Exception), halt(42))
    ).
