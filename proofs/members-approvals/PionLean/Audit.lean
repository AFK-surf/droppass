import Lean
import PionLean.Refine
/-!
What proofs about Pion programs have to keep so that their theorems speak of the programs. A theorem is about a model
kept by hand (`Models.<..>`), and `Px.<f>.ref`, or `Px.<f>.eq_pure`, or `Px.<f>.init.ref` for a constant, says that the
program does what the model does. Lean checks the proofs. It does not see that a `ref` is missing, that one says less
than it seems to, or that a definition of the project stands where the translation should: `audit` does.
-/
open Lean Elab Command

namespace PionLean.Audit

/-- The first part of the name of the module that `n` is from: `Px` and `Pt` are what `pionc` translates. Who a constant
is from is always read here, never off its own name, which anyone may choose. -/
private def origin (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map (env.header.moduleNames[·.toNat]!.getRoot)

/-- `F`, `.none`, or some of these together. -/
private partial def cells (e : Expr) : Bool :=
  e.isFVar || e.isConstOf ``Sem.Locs.none ||
    (e.isAppOfArity ``Sem.Locs.or 2 && e.getAppArgs.all cells)

/-- An instance in `e` that is not the one Lean finds. Written in a statement, one could relate every value to every
value, or none. -/
private def ownInstance (e : Expr) : MetaM (Option MessageData) := do
  let info ← Meta.getFunInfoNArgs e.getAppFn e.getAppNumArgs
  for a in e.getAppArgs, i in info.paramInfo do
    if i.isInstImplicit then
      let own := m!"an instance of its own, {← Meta.ppExpr a}"
      let some found ← Meta.synthInstance? (← Meta.inferType a) | return own
      unless ← pure (a == found) <||> Meta.isDefEq a found do return own
  return none

/-- The `pure` of a program. A project can give `PionM` another one, which a search for an instance would then find. -/
private abbrev programPure : Pure Sem.PionM := inferInstance

/-- What is wrong with `type` as the statement that the program `px` does what the model `f` says, for all arguments
that represent each other. Other premises it may have: two arguments share no cell (one of them is changed), a division
by the argument that `divides` gives for `px` is defined (this leaves out 0 and -1 as that argument, and no more), the
context has the code of the package, and the cell of a constant holds its value. Whether two arguments have to share no
cell it cannot tell: that is for who reads the statement. -/
def wrongRef (f px : Name) (type : Expr) (divides : List (Name × Nat) := []) : MetaM (Option MessageData) :=
    Meta.forallTelescope type fun bs t => do
  let env ← getEnv
  unless origin env px == some `Px do return m!"{px} is not what `pionc` translates"
  if let some (_, l, r) := t.eq? then
    let ok := bs.isEmpty && l.isConstOf px && r.isAppOfArity ``pure 4 && (r.getArg! 3).isConstOf f
    let ok ← pure ok <&&> Meta.isDefEq (r.getArg! 1) (mkConst ``programPure)
    return if ok then none else some m!"it is not `{px} = pure {f}`"
  unless t.isAppOfArity ``Sem.Refines 8 do return m!"it does not end in `Refines`"
  let #[ctx, _, _, _, h, r, m, q] := t.getAppArgs | unreachable!
  unless ctx.isFVar && h.isFVar && r.getAppFn.isConstOf f && m.getAppFn.isConstOf px && q.isAppOf ``Sem.Ok do
    return m!"it is not `Refines Γ H ({f} ..) ({px} ..) (Ok ..)`"
  for e in [t, q] do if let some why ← ownInstance e then return why
  -- The cells that may be written, and those that the result may share: named, not described by a condition.
  let ok := q.getAppArgs
  unless ok.size ≥ 3 && ok[2]! == h && cells ok[0]! && cells ok[1]! do
    return m!"cells {← Meta.ppExpr q}"
  let (xs, ys) := (r.getAppArgs, m.getAppArgs)
  let free (l : Array Expr) := l.all (·.isFVar) && l.toList.eraseDups.length == l.size
  -- A value stands for itself, or for the one in the program that represents it, and neither is in another place.
  let paired := (xs.zip ys).all fun (x, y) => x == y || !ys.contains x && !xs.contains y
  unless xs.size == ys.size && free xs && free ys && paired do return m!"an argument is not arbitrary"
  let mut reps : Array (Expr × Expr × Expr) := #[]
  let mut loose : Array Expr := #[]
  -- The constants, with the variables that stand for their values.
  let mut vals : Array (Name × Expr) := #[]
  let mut held : Array (Name × Expr) := #[]
  for b in bs do
    let p ← Meta.inferType b
    unless ← Meta.isProp p do
      -- Nothing is taken for granted by naming a value that the statement is about, a type, or the cells of a value.
      unless b == ctx || b == h || xs.contains b || ys.contains b || p.isSort ||
          p.isConstOf ``Sem.Locs do loose := loose.push b
      continue
    if let some why ← ownInstance p then return why
    let ps := p.getAppArgs
    let bad := m!"premise {← Meta.ppExpr p}"
    if p.isAppOf ``Sem.Heap.rep then
      -- Once for a pair: in two disjoint places at once it would be nowhere.
      let (F, x, y) := (ps[1]!, ps[ps.size - 2]!, ps.back!)
      unless ps[0]! == h && F.isFVar && x != y && (xs.zip ys).contains (x, y) &&
          !reps.any fun q => q.1 == F || q.2 == (x, y) do return bad
      reps := reps.push (F, x, y)
    else if p.isAppOf ``Sem.Heap.at then
      let (a, v) := (ps[ps.size - 2]!, ps.back!)
      unless ps[0]! == h && a.constName?.bind (origin env) == some `Px do return bad
      held := held.push (a.constName!, v)
    else if let some (_, c, v) := p.eq? then
      -- A model, so its own `ref` is audited.
      unless c.constName?.bind (origin env) == some `Models && v.isAppOf ``Aeneas.Std.Result.ok &&
          loose.contains v.appArg! do return bad
      loose := loose.filter (· != v.appArg!)
      vals := vals.push (`Px ++ c.constName!, v.appArg!)
    else if p.isAppOf ``Sem.DivOk then
      unless ps.size == 3 && divides.any fun (f, i) => f == px && ys[i]? == some ps[2]! do return bad
    else if p.isAppOf ``Sem.Ctx.HasCode then
      unless ps[0]! == ctx && ps[1]!.constName?.bind (origin env) == some `Px do return bad
    else unless p.isAppOf ``Sem.Locs.Disj && free ps do return bad
  -- A constant's cell and its value come together: one alone says something of a cell, or of a name, that is not there.
  if let some (c, _) := held.find? (!vals.contains ·) then return m!"the value of {c}"
  if let some (c, _) := vals.find? (!held.contains ·) then return m!"the cell of {c}"
  if let some b := loose[0]? then return m!"{← Meta.ppExpr b} : {← Meta.ppExpr (← Meta.inferType b)}"
  for x in xs, y in ys do
    unless x == y || reps.any (·.2 == (x, y)) do return m!"{← Meta.ppExpr x} and {← Meta.ppExpr y} are not related"
  return none

/-- The function of whose model `n` is a part: `f` for `f_loop0` and `f_loop0.body`. -/
private partial def loopOf (n : Name) : Option Name := do
  let .str p s := n | none
  match loopOf p with
  | some f => some f
  | none =>
    let parts := s.splitOn "_loop"
    if parts.length > 1 && parts.getLast!.isNat then some (.str p (String.intercalate "_loop" parts.dropLast)) else none

/-- Is `n` in what `f` is made of, by itself or by other declarations of its module? -/
private def madeOf (env : Environment) (f n : Name) : Bool := Id.run do
  let mod := env.getModuleIdxFor? f
  let mut seen : NameSet := {}
  let mut todo := #[f]
  while !todo.isEmpty do
    let u := todo.back!
    todo := todo.pop
    if u == n then return true
    if seen.contains u || env.getModuleIdxFor? u != mod then continue
    seen := seen.insert u
    if let some c := env.find? u then todo := todo ++ c.getUsedConstantsAsSet.toArray
  return false

/-- What an instance in a model may say: how values of its types are compared and shown. With any other class, `Inhabited`
or `HAdd` for one, a model could stand in the instance, without a `ref`. -/
private def plainClasses : List Name := [``BEq, ``Pion.Eq, ``Decidable, ``Ord, ``Hashable, ``Repr]

/-- Checks all that a project keeps by hand, and everything that it rests on. By hand is each imported module that
imports `PionLean` or a translation, or another such module, and the models; but not `PionLean` itself, nor `Px` and
`Pt`, which `pionc` writes.

- No axiom but Lean's three.
- Every function of a module under `Models`, and any other by hand that has the name of a translated one, has its `ref`,
  a theorem that says what `wrongRef` asks for. Only its loops do without. The premise that a division is defined may
  stand only in the `ref`s of the functions `divides`, each (`Px.<f>`) with the place of the divisor among its
  arguments, from 0: the project tells its readers of them.
- How a value lies in the heap (`Rep`, `Plain`, `Codec`) is said only in the modules `reps`, so that who reads the
  `ref`s knows where to look.
- Nothing but theorems is defined by hand under `Px`, where the translation of the program is.

It logs an error for each fault. Gives the `ref`s of the models and the other theorems of these modules. -/
def audit (divides : List (Name × Nat) := []) (reps : Name → Bool := (·.getRoot == `Reps)) :
    CommandElabM (Array Name × Array Name) := do
  let env ← getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let given := [`PionLean, `Px, `Pt]
  let mut hand : Array Bool := #[]
  -- A module comes after those that it imports.
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let rests := data.imports.any fun i =>
      given.contains i.module.getRoot || (env.getModuleIdx? i.module).any (hand.getD ·.toNat false)
    hand := hand.push (!given.contains mod.getRoot && (mod.getRoot == `Models || rests))
  let place (n : Name) : CommandElabM (Option Position) := return (← findDeclarationRangesCore? n).map (·.range.pos)
  -- What of a model has no `ref`, as it is no function of a program.
  let noFunction (n : Name) (d : DefinitionVal) : CommandElabM Bool := do
    let inst (type : Expr) := return (← liftTermElabM <| Meta.isClass? type).any plainClasses.contains
    if ← inst d.type then return true
    -- What `deriving` makes for an instance, which has its place.
    if let some i := env.find? n.getPrefix then
      if (← place n) == (← place i.name) && (← inst i.type) then return true
    if ← liftTermElabM <| Meta.forallTelescopeReducing d.type fun _ t => return t.isSort then return true
    -- Another name of a constructor or a function of the translated types.
    if (← isReducible n) && d.value.eta.constName?.any (origin env · == some `Pt) then return true
    -- A field, but not that of a class, which would be read as a function.
    return (env.getProjectionFnInfo? n).any (!·.fromClass)
  let mut thms : Array Name := #[]
  let mut refs : Array Name := #[]
  let mut bare : Array Name := #[]
  let mut todo : Array (Name × Name) := #[]
  for (n, c) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    let byHand := hand[idx.toNat]!
    if c matches .axiomInfo _ && (byHand || given.contains mod.getRoot) then
      logError m!"{n} is an axiom ({mod})"
      continue
    unless byHand do continue
    todo := todo.push (n, n)
    -- What represents what is read in one place, whether or not the rest of the module sees it (`local`, `private`).
    let cls ← liftTermElabM <| Meta.isClass? c.type
    if let some cls := cls then
      if !reps mod && [``Sem.Rep, ``Sem.Plain, ``Sem.Codec].contains cls then
        logError m!"{n} says how a value is represented ({cls}) in {mod}"
    if c matches .thmInfo _ then
      unless n.isInternalDetail do thms := thms.push n
      continue
    -- What Lean makes of a declaration, and only that, has no place in the source.
    unless (← findDeclarationRangesCore? n).isSome do continue
    let plain := privateToUserName n
    -- A function of such a name would be read as the program's.
    if plain.getRoot == `Px then
      logError m!"{n} is defined by hand ({mod}) under the name of a translated function"
      continue
    let px := `Px ++ plain
    unless mod.getRoot == `Models || origin env px == some `Px do continue
    if c matches .opaqueInfo _ then logError m!"{n} is opaque ({mod}): nothing can be proved of what it does"
    let .defnInfo d := c | continue
    if ← noFunction n d then continue
    -- A loop is a part of its function, which has to have a `ref` itself.
    if let some f := loopOf n then
      if let some (.defnInfo d) := env.find? f then
        if env.getModuleIdxFor? f == some idx && (loopOf f).isNone && !(← noFunction f d) && madeOf env f n then
          continue
    let ref := [`ref, `eq_pure, `init.ref].findSome? fun s => match env.find? (px ++ s) with
      | some (.thmInfo t) => some (s, t)
      | _ => none
    let some (s, ref) := ref | bare := bare.push n
    todo := todo.push (ref.name, ref.name)
    if s != `eq_pure then refs := refs.push ref.name
    if let some why ← liftTermElabM <| wrongRef n (if s == `init.ref then px ++ `init else px) ref.type divides then
      logError m!"{px ++ s} does not say that the program refines the model: {why}"
  -- One walk over all that these rest on. `collectAxioms` for each would do most of it again.
  let mut seen : NameSet := {}
  while h : todo.size > 0 do
    let (n, by_) := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "{by_} rests on {n}, which is not there"
    if c matches .axiomInfo _ && !std.contains n then logError m!"{by_} depends on {n}"
    for u in c.getUsedConstantsAsSet.toList do
      unless seen.contains u do todo := todo.push (u, by_)
  unless bare.isEmpty do logError m!"no Px.<fn>.ref for {bare.qsort Name.lt}"
  return (refs, thms.filter (!refs.contains ·))

end PionLean.Audit
