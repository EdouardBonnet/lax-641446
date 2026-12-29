import Lax641446.UniformPrograms
import Lax641446Proofs.BlockIndex
import Lax641446Proofs.LineWriters

namespace Lax641446Proofs.UniformPrograms
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FiniteIndex
open Lax641446.TargetWriters Lax641446.OrdinaryDecoding Lax641446.ExteriorSelection
open Lax641446.ScoreKeys Lax641446.FourCalibration Lax641446.PrefixLaws Lax641446.ScoreCells
open Lax641446.UniformPrograms Lax641446.TableWriters Lax641446.EntropyRounding
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.PrimitivePrograms Lax641446Proofs.PrefixLaws
open Lax641446Proofs.TowerParameterWriters Lax641446Proofs.FormulaNameWriters
open Lax641446Proofs.ArrayWriters (Small small)
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

private theorem query {b k : ℕ} (T : Test b) (h : T.arity=k) (s : Fin T.seeds) (i : Fin k) :
    Lax641446.KeyWriters.name ((h ▸ raw T s : Program b k).names i) = indices T h s i+1 := by
  subst k
  change Lax641446.KeyWriters.name (some (T.query s i)) = _
  rw [Lax641446.KeyWriters.name,←finSuccEquiv_succ,Equiv.symm_apply_apply]
  rfl

private theorem test {b k : ℕ} (T : Test b) (h : T.arity=k) (s : Fin T.seeds) :
    Lax641446.DemandWriters.code ((h ▸ raw T s : Program b k).test) = acceptance T h s := by
  subst k
  rfl

/--
---
conclusion: Lax641446.UniformPrograms.sampler
---
Pair each formula with the unary index of a seed. On these inputs the
query and truth table machines can read the formula and seed index.
Extending them to all strings gives total machines. Uniform indices
give the original seed law by the numbering bijection.
-/
theorem sampler {X : Formula → Type} [∀ F, Fintype (X F)] [∀ F, Nonempty (X F)]
    (D : Code X) (b : Formula → ℕ) (hb : Polytime encodeFormula unary b)
    (T : ∀ F, Test (b F)) (k : ℕ) (ar : ∀ F, (T F).arity=k)
    (seed : ∀ F, X F → Fin (T F).seeds)
    (law : ∀ F, mapLaw (uniform (X F) inferInstance) (seed F)=(T F).law)
    (read : ∀ {α : Type} (c : α → BitString) (F : α → Formula), Polytime c encodeFormula F →
      ∀ u : ∀ x, X (F x), Reads D c F u →
        (∀ i, Polytime c unary (fun x => indices (T (F x)) (ar (F x)) (seed (F x) (u x)) i)) ∧
        Polytime c unary (fun x => acceptance (T (F x)) (ar (F x)) (seed (F x) (u x)))) :
    ∃ P : Lax641446.DemandWriters.Draws k, ∀ F, Sampled P (encodeFormula F) (T F) := by
  let Z := (F : Formula) × X F
  let code : Z → BitString := fun z => oneIndex (encodeFormula z.1,(D.num z.1 z.2).val)
  have src : Polytime code encodeFormula Sigma.fst :=
    realize _ _ _ _ payload_fp (fun z => payload_block _ _)
  have number : Reads D code Sigma.fst (fun z => z.2) := by
    apply Small.machine
    refine ⟨_,UnaryFn.length pop_fp,fun z => ?_⟩
    simp [code,oneIndex,encodePair,unary]
  obtain ⟨Q,Tt⟩ := read code Sigma.fst src (fun z => z.2) number
  choose g hg eq using fun i => small (Q i)
  obtain ⟨v,hv,ve⟩ := small Tt
  obtain ⟨a,ha,ae⟩ := small hb
  obtain ⟨n,hn,ne⟩ := small D.time
  let P : Lax641446.DemandWriters.Draws k :=
    ⟨a,n,fun x t i => g i (oneIndex (x,t))+1,fun x t => v (oneIndex (x,t)),
     machine_of_unary ha,machine_of_unary hn,
     fun i => realize _ _ _ _ ((hg i).add (UnaryFn.const 1)).mem_FP (fun _ => rfl),
     realize _ _ _ _ hv.mem_FP (fun _ => rfl)⟩
  refine ⟨P,fun F => ?_⟩
  have hd := Nat.zero_lt_of_lt (D.num F (Classical.arbitrary _)).isLt
  refine ⟨ar F,D.count F,hd,fun i => seed F ((D.num F).symm i),?_,ae F,ne F,?_,?_⟩
  · rw [←law F]
    apply law_eq
    intro f
    rw [mean_map,mean_map]
    have card : Fintype.card (X F) = D.count F :=
      (Fintype.card_congr (D.num F)).trans (Fintype.card_fin _)
    simp only [mean,uniform,Fintype.card_fin,card]
    exact (D.num F).symm.sum_comp (fun x => 1/(D.count F:ℝ)*f (seed F x))
  · intro s i
    rw [query]
    have h := eq i ⟨F,(D.num F).symm s⟩
    simp only [code,Equiv.apply_symm_apply] at h
    exact congrArg (·+1) h
  · intro s
    rw [test]
    have h := ve ⟨F,(D.num F).symm s⟩
    simp only [code,Equiv.apply_symm_apply] at h
    exact h

end
end Lax641446Proofs.UniformPrograms
