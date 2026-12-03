import Lax641446.FormulaAddresses
import Mathlib.Tactic

namespace Lax641446Proofs.FormulaAddresses
open Lax641446.GapReduction Lax641446.FormulaAddresses

private lemma count (F : Formula) : (names F).length = 3*F.length := by
  induction F with
  | nil => rfl
  | cons h t ih => change ([h.first.index,h.second.index,h.third.index]++names t).length=3*(t.length+1); simp [ih]; omega

private lemma literalNames (F : Formula) (c : Clause) (hc : c∈F) :
    c.first.index∈names F ∧ c.second.index∈names F ∧ c.third.index∈names F := by
  constructor
  · exact List.mem_flatMap.mpr ⟨c,hc,by simp⟩
  · exact ⟨List.mem_flatMap.mpr ⟨c,hc,by simp⟩,List.mem_flatMap.mpr ⟨c,hc,by simp⟩⟩

private lemma injective_on (F : Formula) {a b : ℕ} (ha : a∈names F) (hb : b∈names F)
    (e : address F a = address F b) : a=b := by
  have bound (x : ℕ) (mem : x∈names F) : (names F).idxOf x < 2^(width F) := by
    refine (List.idxOf_lt_length_iff.mpr mem).trans_le ?_
    rw [count]
    have h := Nat.lt_log2_self (n:=3*F.length+1)
    unfold width; omega
  apply (List.idxOf_inj ha).mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<width F
  · let j : Fin (width F) := ⟨i,hi⟩
    have he := Finset.ext_iff.mp e j
    simpa [address,j] using he
  · have le : 2^(width F) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((bound a ha).trans_le le),Nat.testBit_eq_false_of_lt ((bound b hb).trans_le le)]

/--
---
conclusion: Lax641446.FormulaAddresses.size
---
The binary index of a variable's first occurrence is below the number
of literal positions. The address width is positive even for the
empty formula. Each encoded clause contains a literal sign bit.
-/
theorem size (F : Formula) : 0<width F ∧ 2^(width F) ≤ 2*(3*formulaSize F+1) := by
  have clauses (G : Formula) : G.length ≤ (G.flatMap Clause.encode).length := by
    induction G with
    | nil => simp
    | cons c t ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      have pos : 1 ≤ c.encode.length := by simp [Clause.encode,Literal.encode]
      omega
  have le : F.length ≤ formulaSize F := by
    unfold formulaSize encodeFormula; rw [List.length_append]; have h := clauses F; omega
  have p := Nat.log2_self_le (n:=3*F.length+1) (by omega)
  refine ⟨Nat.zero_lt_succ _,?_⟩
  rw [width,pow_succ]; omega

/--
---
conclusion: Lax641446.FormulaAddresses.assignment
---
At occurring indices the binary address is injective. Extend the values
of a satisfying assignment from these addresses to all addresses. In
the reverse direction compose the finite table with the address map.
-/
theorem assignment (F : Formula) :
    Satisfiable F ↔ ∃ bits : Finset (Fin (width F)) → Bool, ∀ c∈F, c.eval (fun n => bits (address F n))=true := by
  classical
  constructor
  · rintro ⟨v,yes⟩
    let bits (s : Finset (Fin (width F))) := if h : ∃ n∈names F, address F n=s then v h.choose else false
    have agrees (n : ℕ) (hn : n∈names F) : bits (address F n)=v n := by
      let h : ∃ j∈names F, address F j=address F n := ⟨n,hn,rfl⟩
      simp only [bits,dif_pos h,injective_on F h.choose_spec.1 hn h.choose_spec.2]
    refine ⟨bits,fun c hc => ?_⟩
    obtain ⟨h1,h2,h3⟩ := literalNames F c hc
    simpa only [Clause.eval,Literal.eval,agrees _ h1,agrees _ h2,agrees _ h3] using yes c hc
  · rintro ⟨bits,h⟩; exact ⟨_,h⟩

end Lax641446Proofs.FormulaAddresses
