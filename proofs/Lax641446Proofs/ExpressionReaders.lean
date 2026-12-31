import Lax641446.ExpressionReaders
import Lax641446Proofs.AddressReaders

namespace Lax641446Proofs.ExpressionReaders
open Lax641446.GapReduction Lax641446.FormulaAddresses Lax641446.BlockIndex
open Lax641446.ComputedTests Lax641446.MatrixQuestions Lax641446.QueryLists
open Lax641446.TowerComputedPencil Lax641446.AddressReaders Lax641446.FieldLoops
open Lax641446.ExpressionReaders Lax641446.BlockLayout Lax641446.MatrixVerifier
open Lax641446.ClauseOracle Lax641446.ClauseInterpolation Lax641446.ClauseGates
open Lax641446Proofs.ArrayWriters Lax641446Proofs.DenseWriters Lax641446Proofs.LineSampler
open Lax641446Proofs.AddressReaders Lax641446Proofs.FieldLoops
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Fintype K] {q s : ℕ} {e : Fin q ≃ K} {μ : ℝ}
variable {α : Type} {c : α → BitString} {F : α → Formula}

abbrev Family (e : Fin q ≃ K) (s : ℕ) (F : α → Formula) := ∀ x, Expr (Mat e s (F x)) K

def Good (c : α → BitString) (F : α → Formula) (E : Family e s F) :=
  ∃ n : ℕ, (∀ x, (E x).arity=n) ∧
    ∀ A : ∀ x, Mat e s (F x), Entry c F A →
      (∀ (i : ℕ) (h : ∀ x, i<(E x).arity),
        Entry c F (fun x => (E x).location ⟨i,h x⟩ (A x))) ∧
      ∀ a : ℕ → K, Item c (fun x => (E x).result (A x) (fun j => a j.val))

variable {E H : Family e s F}

theorem Good.map (g : Good c F E) (t : K → K) : Good c F (fun x => (E x).map t) := by
  obtain ⟨n,hn,read⟩ := g
  refine ⟨n,hn,fun A ha => ⟨(read A ha).1,fun a => ?_⟩⟩
  exact Item.bin (fun v _ => t v) ((read A ha).2 a) (Item.const ())

theorem Good.join (g : Good c F E) (h : Good c F H) (op : K → K → K) :
    Good c F (fun x => (E x).join (H x) op) := by
  obtain ⟨n,hn,read⟩ := g
  obtain ⟨m,hm,other⟩ := h
  refine ⟨n+m,fun x => congrArg₂ (·+·) (hn x) (hm x),fun A ha => ?_⟩
  obtain ⟨l,r⟩ := read A ha
  obtain ⟨l',r'⟩ := other A ha
  constructor
  · intro i hi
    by_cases b : i<n
    · have le (x : α) : i<(E x).arity := by rw [hn]; exact b
      refine Eq.mp (congrArg (Entry c F (e:=e) (s:=s)) ?_) (l i le)
      funext x
      have eq : (⟨i,hi x⟩ : Fin ((E x).arity+(H x).arity)) =
          Fin.castAdd (H x).arity (⟨i,le x⟩ : Fin (E x).arity) := rfl
      simp only [Expr.join,eq,Fin.addCases_left]
    · have le (x : α) : i-n<(H x).arity := by
        have a : i<(E x).arity+(H x).arity := hi x
        rw [hn] at a
        omega
      refine Eq.mp (congrArg (Entry c F (e:=e) (s:=s)) ?_) (l' (i-n) le)
      funext x
      have eq : (⟨i,hi x⟩ : Fin ((E x).arity+(H x).arity)) =
          Fin.natAdd (E x).arity (⟨i-n,le x⟩ : Fin (H x).arity) := by
        apply Fin.ext
        change i=(E x).arity+(i-n)
        rw [hn,Nat.add_sub_of_le (Nat.le_of_not_lt b)]
      simp only [Expr.join,eq,Fin.addCases_right]
  · intro a
    apply replaceItem (Item.bin op (r a) (r' (fun i => a (n+i))))
    intro x
    dsimp only [Expr.join,Fin.val_castAdd,Fin.val_natAdd]
    simp only [hn]

omit [Fintype K] in
theorem Good.atPerm (g : Good c F E) (t : ∀ x, Equiv.Perm (Mat e s (F x)))
    (read : ∀ A : ∀ x, Mat e s (F x), Entry c F A → Entry c F (fun x => t x (A x))) :
    Good c F (fun x => (E x).atPerm (t x)) := by
  obtain ⟨n,hn,go⟩ := g
  exact ⟨n,hn,fun A ha => go _ (read A ha)⟩

theorem Good.translate (g : Good c F E) {B : ∀ x, Mat e s (F x)} (hb : Entry c F B) :
    Good c F (fun x => changeBy _ (E x) (Equiv.addRight (B x))) :=
  (g.atPerm _ (fun _ ha => plus ha hb)).join g _

theorem Good.shift (g : Good c F E) (r : Bool)
    (t : ∀ x, Bank e s (F x) → Bank e s (F x))
    (read : ∀ V : ∀ x, Bank e s (F x), BankReads c F V → BankReads c F (fun x => t x (V x))) :
    Good c F (fun x => changeBy _ (E x) (shear _ r (t x))) := by
  refine (g.atPerm _ ?_).join g _
  intro A ha
  exact plus ha (fill r (read (fun x => addressData _ (A x)) (fun i j => ha (addr i) (addr j))))

theorem field (D : Data e s μ) (n : Name) :
    Good c F (fun x => fieldExpr _ (D.standard (F x)) (first (F x)) n) := by
  have g : Good c F (e:=e) (s:=s) (fun _ => lookup (Equiv.refl _)) :=
    ⟨1,fun _ => rfl,fun _ ha => ⟨fun _ _ => ha,fun a => Item.const (a 0)⟩⟩
  exact g.translate (selector D n)

omit [Fintype K] in
theorem readItem {f : α → K} (h : Polytime c (code e.symm) f) : Item c f := by
  obtain ⟨m,hm,me⟩ := MatrixEncoding.extend h
  have num : Polytime c Lax641446.MatrixEncoding.unary (fun x => (e.symm (f x)).val) :=
    MatrixEncoding.realize _ _ _ m hm me
  obtain ⟨u,hu,he⟩ := small num
  let dec (i : ℕ) := if h : i<q then e ⟨i,h⟩ else 0
  have pos := Nat.zero_lt_of_lt (e.symm 0).isLt
  refine ⟨_,Fast.bounded (hu.mod (UnaryFn.const q)) q (fun _ => Nat.mod_lt _ pos) dec,fun x => ?_⟩
  simp [he,Nat.mod_eq_of_lt,dec]

omit [Field K] in
theorem writeItem {f : α → K} (h : Item c f) : Polytime c (code e.symm) f := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨g,hg,ge⟩ := MatrixEncoding.extend (Fast.write e.symm hu)
  exact MatrixEncoding.realize _ _ _ g hg (fun x => (ge (c x)).trans (congrArg _ (he x)))

theorem main [CharP K 2] (D : Data e s μ) (src : Polytime c encodeFormula F) (b : Equation) :
    Good c F (fun x => mainExpr _ (D.standard (F x)) (first (F x)) (F x) (address (F x)) b) := by
  have assign (i : Fin 3) := (field (c:=c) (F:=F) D .assignment).atPerm
    (fun x => permute (compute e s (width (F x))) i)
    (fun _ ha r l => ha (swapLabel i r) (swapLabel i l))
  have tab (a : Pattern) : Good c F (e:=e) (s:=s) (fun x => literal (fun A =>
      publicTable (F x) (address (F x)) a (flatten _ (addressData _ A)))) := by
    refine ⟨0,fun _ => rfl,fun A ha => ⟨?_,fun _ => ?_⟩⟩
    · intro i hi
      have eq : (fun x => (literal (fun A : Mat e s (F x) =>
          publicTable (F x) (address (F x)) a (flatten _ (addressData _ A)))).location ⟨i,hi x⟩ (A x)) = A :=
        funext fun x => False.elim (Nat.not_lt_zero _ (hi x))
      rw [eq]
      exact ha
    · exact readItem (Lax641446.AddressReaders.machine c F src A ha a)
  cases b with
  | boolean => exact ((assign 0).join (assign 0) (·*·)).join (assign 0) (·-·)
  | first a =>
    exact (field D (.gate false a)).join
      ((tab a).join ((assign 0).map (fun z => matchValue z (a 0))) (·*·)) (·-·)
  | second a =>
    exact (field D (.gate true a)).join
      (((assign 1).map (fun z => matchValue z (a 1))).join
        ((assign 2).map (fun z => matchValue z (a 2))) (·*·)) (·-·)
  | exclusion a => exact (field D (.gate false a)).join (field D (.gate true a)) (·*·)

theorem slack (D : Data e s μ) (b : Equation) :
    Good c F (fun x => slackExpr _ (D.standard (F x)) (first (F x)) b) := by
  let l := fun i => field (c:=c) (F:=F) D (.slack b i)
  let v := fun x => offBlocks _ (D.standard (F x))
  let w := fun x => diagonalBlocks _ (D.standard (F x)) (fun z => z-1)
  let g := fun x => diagonalBlocks _ (D.standard (F x)) (fun z => z^2-z)
  have left := (l 0).shift false v (fun _ => off D)
  have mid := ((l 1).shift true w (fun _ => diagonal D _)).shift false v (fun _ => off D)
  have right := (l 2).shift false g (fun _ => diagonal D _)
  exact (left.join mid (·+·)).join right (·+·)

set_option maxHeartbeats 600000 in
theorem good [CharP K 2] (D : Data e s μ) (src : Polytime c encodeFormula F) (t : Kind K)
    (v : ∀ x, Param e s (F x) t) (hv : Read c F e s t v) :
    Good c F (fun x => expr D (F x) t (v x)) := by
  cases t with
  | clause b => exact (main D src b).join (slack D b) (·-·)
  | invariance => exact (field D .assignment).translate (B:=fun x => (v x).val) hv
  | additive b bank =>
      obtain ⟨⟨i,r⟩,_⟩ := bank
      obtain ⟨h₁,h₂⟩ := hv
      exact ((field D (.slack b i)).translate (fill r h₁)).translate (fill r h₂)
  | homogeneous b bank a =>
      obtain ⟨⟨i,r⟩,_⟩ := bank
      have h : BankReads c F v := hv
      have mul : BankReads c F (e:=e) (s:=s) (fun x => scaleBlock _ a (v x)) := fun i j => scale a (h i j)
      have f := field (c:=c) (F:=F) D (.slack b i)
      exact (f.translate (fill r mul)).join ((f.translate (fill r h)).map (fun z => a*z)) (·-·)

/--
---
conclusion: Lax641446.ExpressionReaders.compile
---
Each expression has fixed length. Concatenation splits its slots
at a fixed index and splits an answer vector at the same place.
A permutation acts on the base before reading the expression.
Selectors, translations and shears have entry readers, and only
the public clause polynomial needs a formula-dependent literal.
Padding reads the unmodified base.
-/
theorem compile [CharP K 2] (D : Data e s μ) {α : Type} (c : α → BitString)
    (F : α → Formula) (src : Polytime c encodeFormula F) (t : Kind K)
    (v : ∀ x, Param e s (F x) t) (hv : Read c F e s t v)
    (A : ∀ x, Mat e s (F x)) (ha : Entry c F A) :
    (∀ i : Fin 22, Entry c F (fun x => (expr D (F x) t (v x)).padded i (A x))) ∧
    ∀ a : Fin 22 → K, Polytime c (code e.symm) (fun x =>
      (expr D (F x) t (v x)).result (A x) (takeAnswer (present D (F x)) 22 a)) := by
  obtain ⟨n,hn,h⟩ := good D src t v hv
  obtain ⟨loc,result⟩ := h A ha
  constructor
  · intro i
    by_cases lt : i.val<n
    · have lt' (x : α) : i.val<(expr D (F x) t (v x)).arity := by rw [hn]; exact lt
      simpa only [Expr.padded,dif_pos (lt' _)] using loc i.val lt'
    · have le (x : α) : ¬ i.val<(expr D (F x) t (v x)).arity := by rw [hn]; exact lt
      simp only [Expr.padded,dif_neg (le _),Equiv.refl_apply]
      exact ha
  · intro a
    exact writeItem (result (fun i => if h : i<22 then a ⟨i,h⟩ else 0))

end
end Lax641446Proofs.ExpressionReaders
