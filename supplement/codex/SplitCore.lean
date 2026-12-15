import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

/- Private check for the arithmetic step in the arbitrary-ratio construction.
   H = w*D*B, e = m*D*B. The ordinary rows leave only multiples of H.
   The final split index u-1 is unnecessary, as is every index not
   divisible by g. This lemma does not formalize the construction
   or irreducibility of the starting set. -/
namespace SplitCore
theorem hit (u w g m D B : ℤ) (labels : ℤ → ℤ)
    (hu : 1 < u) (hg : 1 < g) (hgu : g ∣ u) (hgw : g ∣ w)
    (hm : IsCoprime m u)
    (hlabel : ∀ i : ℤ, 0 ≤ i → i < u-1 → labels i ∣ B)
    (z : ℤ) :
    ∃ i : ℤ, 0 ≤ i ∧ i < u-1 ∧ g ∣ i ∧
      w*D*B*z ≡ m*D*B*i [ZMOD u*D*labels i] := by
  obtain ⟨a,b,hab⟩ := hm
  let i := (a*w*z) % u
  let t := (a*w*z) / u
  have hh : i + u*t = a*w*z := Int.emod_add_mul_ediv _ _
  have hi : 0 ≤ i := Int.emod_nonneg _ (by omega)
  have hj : i < u := Int.emod_lt_of_pos _ (by omega)
  have hd : g ∣ i := by
    have hs : g ∣ i + u*t := by
      rw [hh]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgw a) z
    exact (dvd_add_left (dvd_mul_of_dvd_left hgu t)).mp hs
  have hi' : i < u-1 := by
    by_contra hn
    have he : u - i = 1 := by omega
    have ho := dvd_sub hgu hd
    rw [he] at ho
    have hle := Int.le_of_dvd (show (0:ℤ)<1 by decide) ho
    omega
  refine ⟨i,hi,hi',hd,?_⟩
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨k,hk⟩ := hlabel i hi hi'
  have eq : m*i - w*z = u * (-(b*w*z + m*t)) := by
    calc
      _ = m*(i+u*t) - (a*m+b*u)*(w*z) - m*(u*t) := by rw [hab]; ring
      _ = _ := by rw [hh]; ring
  refine ⟨k * (-(b*w*z + m*t)), ?_⟩
  calc
    _ = D*B*(m*i-w*z) := by ring
    _ = _ := by rw [eq,hk]; ring

#print axioms hit
end SplitCore
