import Lax641446.ImageNumbering
import Lax641446Proofs.MatrixEncoding
import Lax323828Proofs.PCPFoundation.Classes.P.BoundedQuant

namespace Lax641446Proofs.ImageNumbering
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.TableWriters Lax641446.ImageNumbering
open Lax641446Proofs.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical

private theorem firsts {X : Type} {n : ℕ} (f : Fin n → X) (onto : Function.Surjective f) :
    ∃ g : X → Fin n, (∀ x, f (g x)=x) ∧ ∀ x i, f i=x → (g x).val ≤ i.val := by
  have hit (x : X) : ∃ i : ℕ, ∃ h : i<n, f ⟨i,h⟩ = x := by
    obtain ⟨i,e⟩ := onto x
    exact ⟨i,i.isLt,e⟩
  have spec (x : X) := Nat.find_spec (hit x)
  let g (x : X) : Fin n := ⟨Nat.find (hit x),(spec x).choose⟩
  exact ⟨g,fun x => (spec x).choose_spec,fun x i e => Nat.find_min' (hit x) ⟨i.isLt,e⟩⟩

/--
---
conclusion: Lax641446.ImageNumbering.number
---
The least preimage of each element is a retained index and every
retained index is a least preimage. Counting earlier retained indices
is strictly increasing on these representatives and fills the entire
initial segment.
-/
theorem number {X : Type} {n : ℕ} (f : Fin n → X) (onto : Function.Surjective f)
    (same : ℕ → ℕ → Prop) (good : ∀ i j : Fin n, same i.val j.val ↔ f i=f j) :
    ∃ e : X ≃ Fin (reps n same).card, ∀ (x : X) (hit : ℕ → Prop),
      (∀ i : Fin n, hit i.val ↔ f i=x) → (e x).val=rank n same hit := by
  obtain ⟨g,spec,least⟩ := firsts f onto
  have inj : Function.Injective g := Function.LeftInverse.injective spec
  have mem (x : X) : (g x).val ∈ reps n same := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (g x).isLt,fun i hi hi' => ?_⟩
    let j : Fin n := ⟨i,hi.trans (g x).isLt⟩
    exact Nat.not_le_of_lt hi (least x j (((good j _).mp hi').trans (spec x)))
  let S := reps n same
  let r (x : X) : Fin S.card := ⟨(S.filter (· < (g x).val)).card,by
    apply Finset.card_lt_card
    exact ⟨Finset.filter_subset _ _,fun h =>
      (lt_irrefl _) (Finset.mem_filter.mp (h (mem x))).2⟩⟩
  have strict (x y : X) (h : (g x).val < (g y).val) : (r x).val < (r y).val := by
    dsimp only [r]
    apply Finset.card_lt_card
    exact ⟨Finset.monotone_filter_right _ (fun _ _ ht => ht.trans h),fun sub =>
      (lt_irrefl _) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨mem x,h⟩))).2⟩
  let : Finite X := Finite.of_surjective f onto
  let : Fintype X := Fintype.ofFinite X
  have bij : Function.Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin]
    constructor
    · intro x y eq
      rcases lt_trichotomy (g x).val (g y).val with h|h|h
      · exact ((strict x y h).ne (congrArg Fin.val eq)).elim
      · exact inj (Fin.ext h)
      · exact ((strict y x h).ne (congrArg Fin.val eq.symm)).elim
    · apply Finset.card_bij (fun x _ => (g x).val)
      · exact fun x _ => mem x
      · exact fun x _ y _ h => inj (Fin.ext h)
      · intro i hi
        obtain ⟨hn,novel⟩ := Finset.mem_filter.mp hi
        let j : Fin n := ⟨i,Finset.mem_range.mp hn⟩
        refine ⟨f j,Finset.mem_univ _,Nat.le_antisymm (least _ j rfl) ?_⟩
        exact le_of_not_gt fun lt => novel _ lt ((good _ j).mpr (spec _))
  refine ⟨Equiv.ofBijective r bij,fun x hit h => ?_⟩
  change (S.filter (· < (g x).val)).card=(S.filter fun i => ∀ j < i+1, ¬hit j).card
  congr 1
  ext i
  rw [Finset.mem_filter,Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro lt j hj hhit
    have small : j < (g x).val := by omega
    let a : Fin n := ⟨j,small.trans (g x).isLt⟩
    exact (not_le_of_gt small) (least x a ((h a).mp hhit))
  · exact fun no => lt_of_not_ge fun le => no _ (Nat.lt_succ_of_le le) ((h _).mpr (spec x))

theorem makePair {u v : BitString → BitString} (hu : u∈FP) (hv : v∈FP) :
    (fun z => encodePair (u z,v z))∈FP := Cobham.appendFn_mem_FP (block_fp hu) hv

theorem fast_rank {n : BitString → ℕ} {same : BitString → ℕ → ℕ → Prop}
    {hit : BitString → ℕ → Prop} (hn : UnaryFn n)
    (hs : ∀ {u i j}, u∈FP → UnaryFn i → UnaryFn j → FPPred (fun z => same (u z) (i z) (j z)))
    (ht : ∀ {u i}, u∈FP → UnaryFn i → FPPred (fun z => hit (u z) (i z))) :
    UnaryFn (fun z => (reps (n z) (same z)).card) ∧ UnaryFn (fun z => rank (n z) (same z) (hit z)) := by
  have src := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have novel := FPPred.forall_lt UnaryFn.index (hs src UnaryFn.index UnaryFn.index.lift).not
  have before := FPPred.forall_lt (UnaryFn.index.add (UnaryFn.const 1)) (ht src UnaryFn.index).not
  constructor
  · apply (hn.count novel).of_eq
    intro z
    apply congrArg Finset.card; ext i; simp [reps,fresh]
  · apply (hn.count (novel.and before)).of_eq
    intro z
    apply congrArg Finset.card; ext i; simp [reps,fresh,and_assoc]

/--
---
conclusion: Lax641446.ImageNumbering.machines
---
For each index test earlier indices for equality. A second bounded
test detects targets seen by the current index. Count the indices
passing the first test, and those passing both.
-/
theorem machines (n : BitString → ℕ) (same : BitString → ℕ → ℕ → Prop) (hit : BitString → ℕ → Prop)
    (hn : Polytime id unary n)
    (hs : Polytime indexCode encodeBool (fun p => decide (same p.1.1 p.1.2 p.2)))
    (ht : Polytime oneIndex encodeBool (fun p => decide (hit p.1 p.2))) :
    Polytime id unary (fun z => (reps (n z) (same z)).card) ∧
    Polytime id unary (fun z => rank (n z) (same z) (hit z)) := by
  obtain ⟨s,hs,es⟩ := extend hs
  obtain ⟨t,ht,et⟩ := extend ht
  suffices h : UnaryFn (fun z => (reps (n z) (same z)).card) ∧
      UnaryFn (fun z => rank (n z) (same z) (hit z)) from
    ⟨machine_of_unary h.1,machine_of_unary h.2⟩
  apply fast_rank (unary_of_machine hn)
  · intro u i j hu hi hj
    have fp := mem_FP_comp (makePair (makePair hu hi.mem_FP) hj.mem_FP) hs
    have flag : (fun z => [decide (same (u z) (i z) (j z))])∈FP :=
      mem_FP_of_eq fp fun z => es ((u z,i z),j z)
    exact (FPPred.of_flag flag).of_iff fun _ => decide_eq_true_iff
  · intro u i hu hi
    have fp := mem_FP_comp (makePair hu hi.mem_FP) ht
    have flag : (fun z => [decide (hit (u z) (i z))])∈FP :=
      mem_FP_of_eq fp fun z => et (u z,i z)
    exact (FPPred.of_flag flag).of_iff fun _ => decide_eq_true_iff

end Lax641446Proofs.ImageNumbering
