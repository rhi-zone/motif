# construction log

Lean 4 (v4.32.1), every file `prelude`, no Init, no deps. Lake project in this directory.

Tags:

- **[built]** in the library, `lake build` checks it
- **[scratch]** checked against the built library in a throwaway file, not in the library
- **[spec]** my reading, not checked by anything

"Kernel-level" here means what `prelude` leaves you: `Sort`, Pi, `inductive`/`structure`,
and `Quot` once `Eq` exists. Anything the Lean *frontend* needed on top is listed in §5 and is
not part of the construction.

File map (dependency order):

| file | step |
|---|---|
| `Math2/Root.lean` | root, ambient instance, `Eq` (free on nothing at Prop), quotient unlock |
| `Math2/Free.lean` | kind 2: `Discrete`, `Path`, `Path₀`, `free`, `free₀` |
| `Math2/Op.lean` | kind 1: `op`, `Symm` |
| `Math2/Lawful.lean` | kind 3: `Lawful`, `Cong`, `lawify`, `Skeletal` |
| `Math2/Grid.lean` | kind 4 (self-application) + kind 5: `Fun`, `grid`, `yoneda`/`coyoneda`, units/counits |
| `Math2/Scale.lean` | kind 4: `Root2` (vertical), `End` (horizontal, inverse) |
| `Math2/Compound.lean` | kind 6: `piFam`, `funext` |
| `Math2/Base.lean` | kind 7: `trunc`, `reindex` |

---

## 1. step 0: the root

```lean
structure Root (Ob : Sort u) where
  Hom : Ob → Ob → Sort v
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
```

**[built]** That is the whole root. Decisions and what they cost:

- **Indexed, not fibred.** "Monoid in spans" (`Hom → Ob × Ob` with unit over the diagonal and
  multiplication over the pullback) needs `Σ`, `Eq`, and a pullback. None exist yet. The
  indexed form is a Pi type, which the kernel has. So the kernel picks the presentation: the
  fibred form is downstream (needs shell 1's `Eq` plus a `Σ` that is never produced at shell 1,
  see §3).
- **One object sort.** `Hom : A → B → V` with `A ≠ B` has no `id`, so "with id + composition"
  forces `A = B`. The two-sorted shape is `Shape` with a second sort, a move away, not the root.
- **No laws.** Associativity and unit need an equality between homs. There is no equality at
  step 0. The laws are therefore not part of the root; they turn up in shell 1 as the fixed
  locus of a modality (kind 3), exactly where the synthesis said add-property lives.
- **The coordinates are universe levels.** `u` (object size) and `v` (the value object `V`).
  `v = 0` is `V = Prop`: the turnstile / relation reading, where laws are automatic. `v > 0`
  is the quiver-with-composition reading. One declaration covers both, so "turnstile = arrow"
  is not an analogy, it is one term with a level parameter. Both coordinates are ℕ-valued and
  live in the kernel's universe-level arithmetic, outside every type. That is the synthesis'
  "every grid coordinate is ℕ-valued" showing up as a kernel fact: the ℕ that indexes
  coordinates is the meta-level one.
- **The ambient instance is free.** `Root.pi : Root (Sort u)` with `Hom A B := A → B`. At
  `u = 0` it is `Root.{1,0} Prop`, entailment between propositions **[scratch]**. So the
  "Set" cell and the "Prop" cell of the seeds are one universe-polymorphic term.
- **Point group of the root: Z/2.** `op` is the only reflection (§2.1). Complement does not
  preserve `id`, so it is not a move on the root at all; it would be a move on `Shape` at
  `v = 0`, and it needs `False`, which nothing produces. Slot permutations at 2 slots are `op`.

---

## 2. shell 1: each kind applied once to the root

Orbit means: the image under `op`, the image under the `V` coordinate change (Prop vs Type),
whether the result is lawful, and which commuting squares with other moves were checked.

### 2.1 kind 1, reflection: `op`

- `Root.op` swaps the slots and the arguments of `comp`. **[built]**
- Involution `op_op : Eq R.op.op R` by `Eq.refl` (structure eta + function eta). **[built]**
  Note that stating this needs `Eq`, which is a kind-2 output. The point group's own law is
  invisible until the free move has run once.
- Mirror condition `Symm R := ∀ {a b}, Hom a b → Hom b a` (property at `v = 0`, structure
  above) and `Symm.op`. **[built]**
- Orbit of the *laws* under `op`: `Lawful.op` sends `assoc` to its `symm` and swaps `unit_l`
  with `unit_r`. **[built]** The category seed's "assoc is self-dual, the unit laws are
  paired" is checked.
- **Short.** The two projections onto the mirror (core `R ∩ Rᵒᵖ`, symmetric closure
  `R ∪ Rᵒᵖ`) need a product and a coproduct in `V`. `Sort` has neither (§3). Not built,
  branch stopped.

### 2.2 kind 2, free ⊣ forget

- Forget is the projection `Root.Hom : Root Ob → Shape Ob`. **[built]**
- Free on a shape: `Path H` (`Sort (max 1 u v)`) and `Path₀ H` (`Prop`). Free on no
  generators: `Eq` (`Prop`) and `Discrete` (`Sort (max 1 v)`). Four declarations for one move
  at two coordinate values, because the kernel refuses an inductive that may or may not be
  `Prop` depending on a level parameter. **[built]** So the `V` coordinate is uniform on the
  root and non-uniform on the free move: the first place the Prop/Type split is forced.
- The Type-level free root **bumps the value level to `max 1 u v`**: a path stores its
  intermediate objects, so object size leaks into hom size. The Prop twin does not pay this.
  **[built]** (the kernel rejected `Sort (max 1 v)` for `Path`).
- Unit `Path.single`, counit `Root.free_counit : Fun (free R.Hom) R` (fold by `comp`).
  **[built]**
- **Free lands inside the lawful locus**: `free_lawful`, `free₀_lawful`, `eq_lawful`,
  `discrete_lawful`. **[built]** For the Prop ones this is `Lawful.ofProp` (proof
  irrelevance); for the Type ones it is induction with `congrArg`.
- **`Eq` is the kernel's `Eq`.** `init_quot` only accepts an environment whose `Eq` has
  exactly this form, and it accepted this one. So the free-on-nothing root at `V = Prop` is
  certified to be the kernel's equality, and it unlocks `Quot`. That is the one place a
  kernel primitive is *gated* on a constructed object.
- Orbit under `op`: `(free H).op` and `free (fun a b => H b a)` are not definitionally equal
  **[scratch]**; they are isomorphic by path reversal. The witness is not built. Obligation.
- Orbit under `V`: truncation commutes with free, both directions, `trunc_free` /
  `free_trunc`. **[built]**
- Cofree (a right adjoint to forget): not found. **[spec]** it does not exist for
  `Root → Shape`, same as `Grp → Set`. Recorded as a boundary, not a gap.
- Address note: `Eq` already has two readings, free-on-nothing at Prop (here) and the strict
  2-cell that makes laws (kind 4, `Root2` with `two := Root.eq`). They are the same term, so
  this is a commuting square, not an ambiguity.

### 2.3 kind 3, idempotent adjunction (modality)

- Fixed locus: `Lawful R` (assoc, unit_l, unit_r as `Eq` on homs). **[built]**
- **At `V = Prop` the modality is the identity**: `Lawful.ofProp` proves every `Root.{u,0}`
  lawful by `Eq.refl`. **[built]** The category seed's square "preorder = root at Prop =
  lawful root at Prop" is checked; the two addresses are one cell.
- Reflector: `lawify R` quotients every hom by `Cong R`, the congruence generated by the three
  laws and closed under `comp` on either side. `lawify_lawful`, and the unit
  `lawify_unit : Fun R R.lawify`. **[built]** `Quot.lift` nested with `Quot.ind` avoids
  function extensionality.
- The ambient instance is lawful, `pi_lawful`, and so is the grid, `grid_lawful`, both by
  `Eq.refl`. **[built]**
- **Kernel asymmetry between kinds 2 and 3.** Kind 2 is primitive (`inductive`). Kind 3 is
  derived: its reflector needs `Quot`, which needs `Eq`, which is a kind-2 output. Every
  inductive looks "free" syntactically, including the idempotent ones (`Eq`, `Trunc`), so
  "kind = what the monad does" cannot be read off the declaration; it has to be proved
  (`Lawful.ofProp` is that proof for the lawfulness modality at Prop).
- **Short.** (a) Idempotence and the universal property of `lawify` need an iso-of-roots
  notion; not built. (b) `lawify` vs `op`: isomorphic, not definitional; witness not built.
  (c) `Skeletal` (antisymmetry) is stated, `Skeletal.op` checked **[built]**, but its
  reflector must transport `Hom` along a quotient of *objects*, i.e. rewrite a `Sort`-valued
  family along `Quot`, which needs `propext`/univalence-shaped input that nothing produces.
  Branch stopped.

### 2.4 kind 4, scaling

- **Vertical**: `Root2` = a root whose every hom carries a root. Two reflections, `op` (outer)
  and `co` (inner), each involutive, and they commute: `op_op`, `co_co`, `op_co`, all by
  `Eq.refl`. **[built]** Point group at level 2 is Z/2 × Z/2, as the foundations seed
  predicted. Missing: horizontal composition of 2-cells (needs `comp` to act on the inner
  roots, a `Fun`), shell 2.
- **Self-application**: `Fun R S` (object map + hom map, no laws) and
  `grid Ob : Root (Root Ob)` with `Fun` as its homs. `grid_lawful` by `Eq.refl`. `Fun.op`
  shows `op` is a (covariant) endo-map of the grid. **[built]** `Fun` carries no
  preservation laws; lawful functors are the kind-3 modality applied to the grid, shell 2.
  The grid at fixed `Ob` only; varying `Ob` needs `Σ`.
- **Horizontal, inverse direction** (many objects → one): `End R a : Root (Eq a a)`.
  **[built]** The construction has exactly one family of one-element types at this point,
  the self-equalities `Eq a a`, so that is where the one-object root lives. `End_op` and
  `Lawful.End` **[built]**. The forward direction (delooping a monoid) is the identity here:
  "monoid" is not a separate cell, it is the `Ob` coordinate at a one-element type. But a
  monoid *on its own*, not attached to some `a : Ob`, needs `PUnit`, which nothing produces.
- Internalization (root in `C`), monoid-in-spans, microcosm: all need the fibred form (`Σ`).
  Not at shell 1.

### 2.5 kind 5, dualizing-object witness

- The two representables: `yoneda R d : Fun R.op Root.pi` and `coyoneda R d : Fun R Root.pi`,
  `op`-twins of each other. **[built]**
- The witness proper (an equivalence `R ≃ R.op` induced by an object `D`) does not exist on
  the root, and the synthesis says it should not: witnesses appear at cells like "group",
  where `op` becomes inner. Consistent. Also nothing to state it with yet (no iso of roots).

### 2.6 kind 6, compound

- `piFam : (I → Root Ob) → Root Ob`, the dependent product of a family over one `Ob`. The
  kernel's only primitive limit. `piFam_op` by `Eq.refl`. **[built]**
- `Lawful.piFam` needs `funext`, which is derived from `Quot.sound` + `congrArg` in the
  standard way. **[built]** Reading: equality on the compound is the compound of equalities,
  and it is a *theorem* here, not an axiom, because `Quot` was already unlocked by kind 2.
- **Short.** (a) A binary product needs a two-element index type; none is produced. (b) The
  coproduct of roots needs `Σ`. (c) A distributive law / interchange between two
  compositions only typechecks at one object or on a two-sorted shape; that is
  Eckmann-Hilton at `End`, shell 2.

### 2.7 kind 7, change of base

- Value base, `Sort v → Prop`: `Trunc` and `Root.trunc : Root.{u,v} Ob → Root.{u,0} Ob`.
  `trunc_op` by `Eq.refl` (the two `comp`s nest the eliminators in opposite order, but they
  are proofs of one `Prop`, so proof irrelevance closes it). `trunc_lawful`. Commutes with
  free (§2.2). **[built]** `trunc` is idempotent, so it is also a kind-3 instance: kinds 3
  and 7 share this address.
- Object base, along `f : Ob' → Ob`: `reindex f R`, `reindex_op`, `Lawful.reindex`,
  `reindex_fun : Fun (reindex f R) R`. **[built]** This is the middle of `Lan ⊣ res ⊣ Ran`;
  neither adjoint is built (Lan needs `Quot` over objects, Ran needs ends).
- **Short.** The reverse value base change `Prop → Sort v` needs `PLift`; nothing produces
  it. Half the orbit of kind 7.

---

## 3. where the invariant tripped

Every place the orbit came up short, and what it wanted:

| branch | wanted | produced by any shell-1 move? |
|---|---|---|
| mirror projections (core, symmetric closure) | product and coproduct in `V` | no |
| skeletal reflector | rewriting a `Sort` family along an object quotient (`propext`-shaped) | no |
| binary compound | a two-element index type | no |
| coproduct of roots | `Σ` | no |
| base change `Prop → Type` | `PLift` | no |
| a monoid not attached to an object | `PUnit` | no |
| fibred presentation, internalization, grid over varying `Ob` | `Σ` and pullbacks | no |
| `free` vs `op`, `lawify` vs `op` | an iso-of-roots notion, plus the witnesses | statable now, not built |
| cofree, `Lan`, `Ran` | right/left adjoints that (spec) do not exist or need ends/coends | no |

The first six rows are one shortage. **The kernel gives `Sort` a closed structure (Pi) and no
monoidal structure**: no unit, product, sum, lift, or truth-value transport. Everything that
came up short needs one of `PUnit`, `PProd`, `PSum`, `PSigma`, `PLift`, `propext`. Each of those
is an inductive (or an axiom), which in this vocabulary is a kind-2 move applied *inside the
ambient instance* `Root.pi`, not to the root-as-concept. So the concept-level shell 1 is
complete modulo the last two rows, and what is missing is shell 1 of the *instance*.

Whether instance-level moves count as construction steps is a fork in the method, not
something the construction decides. Until it is decided, every branch above stays stopped.

---

## 4. seed hypothesis, scored

- **Root shape `Hom : A → B → V` with one bolt-on.** Held, with `A = B` forced by `id`. The
  bolt-on for this region is nothing: the root's own coordinates (`u`, `v`) already separate
  the turnstile from the quiver.
- **ℕ is the one thing the shape cannot make; coordinates are ℕ-valued.** Both held at the
  root: the coordinates are universe levels. But at shell 2 the construction *does* make ℕ:
  `Path (@Eq Ob) a a` with `nil` as zero and `cons n (Eq.refl a)` as successor typechecks
  **[scratch]**, and so does the Type twin over `Discrete`. This is the seeds' "free monoid on
  one generator", literally free applied to free-on-nothing at one object. The synthesis'
  point stands in a sharper form: the infinity axiom is the `inductive` command, and it is
  spent at the free move. ℕ is not an import; `inductive` is. Not built into the library
  (shell 2).
- **`op` is the single reflection.** Held. Complement is excluded for a reason the seeds did
  not give: it fails to preserve `id`, so it is not a move on the root, only on `Shape`.
- **Three real kinds plus base change.** Modality: held, built, but kernel-derived (needs
  `Quot`, needs `Eq`, needs kind 2 first). Dualizing witness: only the representables exist
  at this shell, as expected. Compound: only the Pi-compound exists; binary compounds need
  products the kernel does not have. Base change: `trunc` and `reindex` are functors on the
  grid as the synthesis said, and `trunc` is simultaneously a modality, so kinds 3 and 7
  overlap on it.
- **"Kind = what the monad does."** Cannot be read off kernel syntax: `Eq`, `Trunc`, `Path`
  are all inductives and look identical as declarations. It has to be proved per case
  (`Lawful.ofProp` is the idempotence-at-Prop proof). Held as a classification, not as a
  syntactic test.
- **Add-property is a modality.** Held and built: `Lawful` is the locus, `lawify` the
  reflector, `Fun R R.lawify` the unit.
- **Kill-shot: unique addresses.** Collisions appear at shell 1 already: `Eq` (free on
  nothing / strict 2-cell), preorder (root at Prop / lawful at Prop), `trunc` (kind 3 / kind
  7), `Root.eq` vs `Root.discrete` (one move, two declarations by the universe rule). Each is
  a *checked commuting square*, not an ambiguity: the two routes land on the same term. So
  far the evidence reads as "an address is an orbit under commuting squares", not as the
  map being ill-defined. Whether that is the kill-shot firing or being defused is a reading
  the construction cannot make.

---

## 5. frontend artifacts (not kernel facts)

Listed so nobody mistakes them for construction steps.

- `unsafe axiom lcErased / lcAny / lcVoid : Type` at the top of `Root.lean`. The code
  generator needs them to exist to emit anything; `unsafe`, so no safe declaration can use
  them.
- `init_quot` only takes effect in a module with **no imports** (`Environment` sets
  `quotInit := !imports.isEmpty`, assuming Prelude did it). So `Eq` and `init_quot` sit at the
  end of `Root.lean`, after the root, instead of in `Free.lean`. Construction order is
  unchanged; file boundary is not.
- `noncomputable` on every definition that uses a recursor directly (`Path.append`,
  `Root.discrete`, `free`, `free_counit`) or `Quot.lift` (`lawify` and its helpers,
  `funext`'s helper). The compiler's structural-recursion machinery needs `PUnit`/`PProd`
  (`casesOn`, `brecOn` are not even generated without them), and its `Quot` support needs
  Prelude internals. Kernel checking is unaffected.
- `autoImplicit = false` in `lakefile.toml`, because with it on an unknown identifier becomes
  a silently bound variable (seen once during the build).
- `set_option linter.checkUnivs false in` on `Root2`, whose three levels only meet in a `max`.

---

## 6. shell 2, observed but not built

- ℕ as `Path Eq a a` (§4).
- Horizontal composition on `Root2`; lawful functors (modality on the grid); the grid over
  varying `Ob`.
- `Path.reverse` and the `free`/`op` iso; the `lawify`/`op` iso; idempotence and universal
  property of `lawify`.
- Eckmann-Hilton: two compositions on `End R a` with interchange.
- Everything in §3 once the instance-level fork is decided.
