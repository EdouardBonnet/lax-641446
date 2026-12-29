import Lax641446.KeyWriters
import Lax641446Proofs.MatrixEncoding
import Lax323828Proofs.PCPFoundation.Classes.P.BoundedQuant

namespace Lax641446Proofs.KeyWriters
open Lax641446.ScoreKeys Lax641446.KeyWriters Lax641446.GapReduction
open Lax641446Proofs.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section

variable {a b g : ℕ}

private abbrev Raw (a : ℕ) := (Fin a → ℕ) × ℕ
private def raw (d : Description b a g) : Raw a := (fun i => name (d.1 i),table d.2)
private def join (d e : Raw a) (i : Bool × Fin a) := if i.1 then e.1 i.2 else d.1 i.2

private def value (g : ℕ) (t : ℕ) (r : Cube a) :=
  ∑ f : RowTable a g, if t=table f then (f r).val else 0

private theorem value_table (f : RowTable a g) (r : Cube a) :
    value g (table f) r = (f r).val := by
  simp [value,table,Fin.val_inj]

private def same (g : ℕ) (d e : Raw a) : Prop :=
  ∀ r : Bool × Fin a → Bool,
    (∀ i, join d e i = 0 → r i = false) →
    (∀ i j, join d e i = join d e j → r i = r j) →
    value g d.2 (fun i => r (false,i)) = value g e.2 (fun i => r (true,i))

private theorem same_iff (d e : Description b a g) :
    same g (raw d) (raw e) ↔ evaluate d = evaluate e := by
  let n (i : Bool × Fin a) := if i.1 then e.1 i.2 else d.1 i.2
  have code (i) : join (raw d) (raw e) i = name (n i) := by
    simp only [join,raw,n]; split <;> rfl
  have inj : Function.Injective (name (b:=b)) :=
    fun _ _ eq => (finSuccEquiv b).symm.injective (Fin.ext eq)
  have zero : name (none : Option (Fin b)) = 0 := by
    rw [name,←finSuccEquiv_zero,Equiv.symm_apply_apply]; rfl
  constructor
  · intro h
    funext w
    let r (i) := ((n i).map w).getD false
    have ok := h r (by
      intro i hi
      rw [code,←zero] at hi
      simp [r,inj hi]) (by
      intro i j eq
      rw [code,code] at eq
      simp only [r,inj eq])
    simp only [raw,value_table] at ok
    exact Fin.ext ok
  · intro eq r pad consistent
    let w (x : Fin b) := decide (∃ i, n i = some x ∧ r i = true)
    have realize (i) : ((n i).map w).getD false = r i := by
      cases h : n i with
      | none => exact (pad i (by rw [code,h,zero])).symm
      | some x =>
        change w x = r i
        apply Bool.eq_iff_iff.mpr
        rw [show w x = true ↔ _ from decide_eq_true_iff]
        exact ⟨fun ⟨j,hj,v⟩ => (consistent i j (by rw [code,code,h,hj])).trans v,
          fun v => ⟨i,h,v⟩⟩
    have left : (fun i => r (false,i)) = restrictBits d.1 w :=
      funext fun i => (realize (false,i)).symm
    have right : (fun i => r (true,i)) = restrictBits e.1 w :=
      funext fun i => (realize (true,i)).symm
    simp only [raw,value_table,left,right]
    exact congrArg Fin.val (congrFun eq w)

private def cap (a g b : ℕ) := (b+1)^a * Fintype.card (RowTable a g)

private def atIndex (a g b i : ℕ) : Raw a :=
  let m := Fintype.card (RowTable a g)
  (fun j => i / m / (b+1)^j.val % (b+1), i % m)

private def description (a g b : ℕ) (i : Fin (cap a g b)) : Description b a g :=
  let p : Fin ((b+1)^a) × Fin (Fintype.card (RowTable a g)) := finProdFinEquiv.symm i
  (fun j => finSuccEquiv b (finFunctionFinEquiv.symm p.1 j), (Fintype.equivFin _).symm p.2)

private theorem read_index (i : Fin (cap a g b)) :
    raw (description a g b i) = atIndex a g b i := by
  simp only [raw,description,table,name,Equiv.apply_symm_apply,Equiv.symm_apply_apply]
  rfl

private theorem covered (d : Description b a g) :
    ∃ i : Fin (cap a g b), description a g b i = d := by
  refine ⟨finProdFinEquiv (finFunctionFinEquiv (fun j => (finSuccEquiv b).symm (d.1 j)),
    Fintype.equivFin _ d.2),?_⟩
  simp only [description,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

private def novel (a g b i : ℕ) :=
  ∀ j < i, ¬same g (atIndex a g b i) (atIndex a g b j)
private def reps (a g b : ℕ) := (Finset.range (cap a g b)).filter (novel a g b)
private def earlier (g b : ℕ) (d : Raw a) :=
  (reps a g b).filter (fun i => ∀ j < i+1, ¬same g d (atIndex a g b j))

private def semantic (i : Fin (cap a g b)) : Key b a g :=
  ⟨evaluate (description a g b i),_,rfl⟩
private theorem hits (x : Key b a g) :
    ∃ i : ℕ, ∃ h : i < cap a g b, semantic ⟨i,h⟩ = x := by
  obtain ⟨_,d,rfl⟩ := x
  obtain ⟨i,hi⟩ := covered d
  exact ⟨i,i.isLt,Subtype.ext (by simp [semantic,hi])⟩
private def first (x : Key b a g) := Nat.find (hits x)

private theorem first_spec (x : Key b a g) :
    ∃ h : first x < cap a g b, semantic ⟨first x,h⟩ = x := Nat.find_spec (hits x)

private theorem first_min (x : Key b a g) (i : Fin (cap a g b)) :
    first x = i.val ↔ semantic i = x ∧ novel a g b i := by
  rw [first,Nat.find_eq_iff]
  constructor
  · rintro ⟨⟨_,hi⟩,min⟩
    refine ⟨hi,fun j hj h => min j hj ⟨hj.trans i.isLt,?_⟩⟩
    let v : Fin (cap a g b) := ⟨j,hj.trans i.isLt⟩
    change same g (atIndex a g b i) (atIndex a g b v) at h
    rw [←read_index,←read_index,same_iff] at h
    exact (Subtype.ext h.symm : semantic v = semantic i).trans hi
  · rintro ⟨hi,min⟩
    refine ⟨⟨i.isLt,hi⟩,?_⟩
    rintro j hj ⟨lt,h⟩
    let v : Fin (cap a g b) := ⟨j,lt⟩
    apply min j hj
    change same g (atIndex a g b i) (atIndex a g b v)
    rw [←read_index,←read_index,same_iff]
    exact congrArg Subtype.val (hi.trans h.symm)

private theorem mem_reps (x : Key b a g) : first x ∈ reps a g b := by
  obtain ⟨lt,_⟩ := first_spec x
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,
    ((first_min x ⟨_,lt⟩).mp rfl).2⟩

private theorem earlier_eq (d : Description b a g) :
    earlier g b (raw d) = (reps a g b).filter (· < first (⟨evaluate d,d,rfl⟩ : Key b a g)) := by
  let x : Key b a g := ⟨evaluate d,d,rfl⟩
  apply Finset.filter_congr
  intro i hi
  have lt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  constructor
  · intro no
    by_contra! ge
    obtain ⟨bound,h⟩ := first_spec x
    apply no (first x) (Nat.lt_succ_of_le ge)
    let v : Fin (cap a g b) := ⟨_,bound⟩
    change same g (raw d) (atIndex a g b v)
    rw [←read_index,same_iff]
    exact congrArg Subtype.val h.symm
  · intro h j hj eq
    let v : Fin (cap a g b) := ⟨j,(Nat.le_of_lt_succ hj).trans_lt lt⟩
    change same g (raw d) (atIndex a g b v) at eq
    rw [←read_index,same_iff] at eq
    exact Nat.find_min (hits x) ((Nat.le_of_lt_succ hj).trans_lt h) ⟨v.isLt,Subtype.ext eq.symm⟩

private def prefixCount (s : Finset ℕ) (i : ℕ) := (s.filter (· < i)).card

private theorem strict (s : Finset ℕ) {i j : ℕ} (hi : i ∈ s) (h : i < j) :
    prefixCount s i < prefixCount s j := by
  apply Finset.card_lt_card
  refine ⟨Finset.monotone_filter_right _ (fun _ _ ht => lt_trans ht h),fun sub => ?_⟩
  exact (lt_irrefl i) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hi,h⟩))).2

private def index (x : Key b a g) : Fin (reps a g b).card :=
  ⟨prefixCount (reps a g b) (first x),by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    exact (lt_irrefl _) (Finset.mem_filter.mp (h (mem_reps x))).2⟩

private theorem index_bijective (a g b : ℕ) :
    Function.Bijective (index (a:=a) (b:=b) (g:=g)) := by
  let := Fintype.ofFinite (Key b a g)
  have inj : Function.Injective (first (a:=a) (g:=g) (b:=b)) := by
    intro x y h
    obtain ⟨lt,hx⟩ := first_spec x
    obtain ⟨lt',hy⟩ := first_spec y
    exact hx.symm.trans ((congrArg semantic (Fin.ext h)).trans hy)
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin]
  constructor
  · intro x y eq
    have he := congrArg Fin.val eq
    rcases lt_trichotomy (first x) (first y) with lt|same|gt
    · exact ((strict _ (mem_reps x) lt).ne he).elim
    · exact inj same
    · exact ((strict _ (mem_reps y) gt).ne he.symm).elim
  · apply Finset.card_bij (fun x _ => first x)
    · exact fun x _ => mem_reps x
    · exact fun _ _ _ _ eq => inj eq
    · intro i hi
      obtain ⟨lt,hn⟩ := Finset.mem_filter.mp hi
      let v : Fin (cap a g b) := ⟨_,Finset.mem_range.mp lt⟩
      exact ⟨semantic v,Finset.mem_univ _,(first_min _ v).mpr ⟨rfl,hn⟩⟩

theorem power {f : BitString → ℕ} (hf : UnaryFn f) (k : ℕ) :
    UnaryFn (fun z => f z ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using UnaryFn.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem finite_all {α : Type} [Fintype α] {p : BitString → α → Prop}
    (hp : ∀ x, FPPred (fun z => p z x)) : FPPred (fun z => ∀ x, p z x) := by
  suffices ∀ s : Finset α, FPPred (fun z => ∀ x ∈ s, p z x) by
    simpa only [Finset.mem_univ,forall_true_left] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using FPPred.const True
  | insert x s _ ih => exact ((hp x).and ih).of_iff (fun z => by simp)

theorem finite_sum {α : Type} (s : Finset α) (f : α → BitString → ℕ)
    (hf : ∀ i, UnaryFn (f i)) : UnaryFn (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using UnaryFn.const 0
  | insert x s h ih => simpa only [Finset.sum_insert h] using (hf x).add ih

private theorem imp {p q : BitString → Prop} (hp : FPPred p) (hq : FPPred q) :
    FPPred (fun z => p z → q z) := (hp.not.or hq).of_iff fun _ => or_iff_not_imp_left.trans (by simp)

private def Fast (d : BitString → Raw a) :=
  (∀ i, UnaryFn (fun z => (d z).1 i)) ∧ UnaryFn (fun z => (d z).2)

private theorem Fast.lift {d : BitString → Raw a} (h : Fast d) :
    Fast (fun z => d (pairFst z)) := ⟨fun i => (h.1 i).lift,h.2.lift⟩

private theorem fast_value (g : ℕ) (r : Cube a) {t : BitString → ℕ} (ht : UnaryFn t) :
    UnaryFn (fun z => value g (t z) r) :=
  finite_sum _ _ fun f => UnaryFn.ite (FPPred.eq ht (UnaryFn.const (table f)))
    (UnaryFn.const (f r).val) (UnaryFn.const 0)

private theorem fast_same (g : ℕ) {d e : BitString → Raw a} (hd : Fast d) (he : Fast e) :
    FPPred (fun z => same g (d z) (e z)) := by
  have atPos (i : Bool × Fin a) : UnaryFn (fun z => join (d z) (e z) i) := by
    rcases i with ⟨_|_,j⟩
    · exact hd.1 j
    · exact he.1 j
  unfold same
  apply finite_all
  intro r
  exact imp (finite_all fun i => imp (FPPred.eq (atPos i) (UnaryFn.const 0)) (FPPred.const _))
    (imp (finite_all fun i => finite_all fun j => imp (FPPred.eq (atPos i) (atPos j)) (FPPred.const _))
      (FPPred.eq (fast_value _ _ hd.2) (fast_value _ _ he.2)))

private theorem fast_at (a g : ℕ) {b i : BitString → ℕ} (hb : UnaryFn b) (hi : UnaryFn i) :
    Fast (fun z => atIndex a g (b z) (i z)) := by
  have m := UnaryFn.const (Fintype.card (RowTable a g))
  have base := hb.add (UnaryFn.const 1)
  exact ⟨fun j => (((hi.div m).div (power base j.val)).mod base),hi.mod m⟩

private theorem fresh (g : ℕ) {d : BitString → Raw a} {b n : BitString → ℕ}
    (hb : UnaryFn b) (hd : Fast d) (hn : UnaryFn n) :
    FPPred (fun z => ∀ j < n z, ¬same g (d z) (atIndex a g (b z) j)) := by
  refine (FPPred.forall_lt hn (fast_same g hd.lift (fast_at a g hb.lift UnaryFn.index)).not).of_iff ?_
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]

private theorem fast_novel (a g : ℕ) {b : BitString → ℕ} (hb : UnaryFn b) :
    FPPred (fun w => novel a g (b (pairFst w)) (pairSnd w).length) :=
  fresh g hb.lift (fast_at a g hb.lift UnaryFn.index) UnaryFn.index

private theorem fast_cap (a g : ℕ) {b : BitString → ℕ} (hb : UnaryFn b) :
    UnaryFn (fun z => cap a g (b z)) :=
  (power (hb.add (UnaryFn.const 1)) a).mul (UnaryFn.const _)

private theorem fast_count (a g : ℕ) {b : BitString → ℕ} (hb : UnaryFn b) :
    UnaryFn (fun z => (reps a g (b z)).card) := by
  refine ((fast_cap a g hb).count (fast_novel a g hb)).of_eq ?_
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate,reps]

private theorem fast_index (g : ℕ) {b : BitString → ℕ} {d : BitString → Raw a}
    (hb : UnaryFn b) (hd : Fast d) : UnaryFn (fun z => (earlier g (b z) (d z)).card) := by
  have test := (fast_novel a g hb).and (fresh g hb.lift hd.lift (UnaryFn.index.add (UnaryFn.const 1)))
  refine ((fast_cap a g hb).count test).of_eq ?_
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate,earlier,reps,Finset.filter_filter]

/--
---
conclusion: Lax641446.KeyWriters.numbering
---
Read the padded name list in base $b+1$ and the table as one fixed
finite index. Test equality on the formal answer rows consistent with
all names in both lists. A row is realizable exactly when equal names
agree and absent names read false. Keep the first occurrence of each
function, and count those strictly before the first occurrence of the
query. Both scans are bounded by the number of descriptions.
-/
theorem numbering (a g : ℕ) (_hg : 0 < g) : Nonempty (Reader a g) := by
  refine ⟨⟨fun b => (reps a g b).card,fun b n t => (earlier g b (n,t)).card,
    fun b => Equiv.ofBijective _ (index_bijective a g b),?_,?_,?_⟩⟩
  · intro b n t
    change (earlier g b (raw (n,t))).card = _
    rw [earlier_eq]
    rfl
  · exact fun _ hb => machine_of_unary (fast_count a g (unary_of_machine hb))
  · intro b n t hb hn ht
    exact machine_of_unary (fast_index (a:=a) (d:=fun z => (n z,t z)) g (unary_of_machine hb)
      ⟨fun i => unary_of_machine (hn i),unary_of_machine ht⟩)
end
end Lax641446Proofs.KeyWriters
