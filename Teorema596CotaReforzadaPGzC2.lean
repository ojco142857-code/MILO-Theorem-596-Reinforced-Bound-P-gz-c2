import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Nivel3

/-- Extracto fiel del Teorema #596 del Índice Maestro de MILO
    (`FORMAL_N3/AuditoriaSeccion8_10.lean`, líneas 149–180, Sección `8.10`):
    refuerzo de la cota universal de `P` por `g_z`: si `g_z ∣ K_A` (`K_A ≠ 0`) y
    `P^4 * K_A^2 < 289 * F^4 * P^2 * Q^3`, entonces `g_z^2 * P^2 < 289 * F^4 * Q^3`. -/
theorem cota_reforzada_P_gz_c2
    (gz P F Q KA : ℤ)
    (hP : 0 < P)
    (hKA : KA ≠ 0)
    (hgzKA : gz ∣ KA)
    (hbound : P ^ 4 * KA ^ 2 < 289 * F ^ 4 * P ^ 2 * Q ^ 3) :
    gz ^ 2 * P ^ 2 < 289 * F ^ 4 * Q ^ 3 := by
  rcases hgzKA with ⟨k, rfl⟩
  have hk_nz : k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hKA; exact hKA rfl
  have hk2 : 1 ≤ k ^ 2 := by
    rcases lt_or_gt_of_ne hk_nz with hneg | hpos
    · have h1 : 1 ≤ -k := by omega
      have h2 : 1 * 1 ≤ (-k) * (-k) := mul_le_mul h1 h1 (by decide) (by omega)
      have h3 : (-k) * (-k) = k ^ 2 := by ring
      linarith only [h2, h3]
    · have h1 : 1 ≤ k := by omega
      have h2 : 1 * 1 ≤ k * k := mul_le_mul h1 h1 (by decide) (by omega)
      have h3 : k * k = k ^ 2 := by ring
      linarith only [h2, h3]
  have hP4gz2 : 0 ≤ P ^ 4 * gz ^ 2 := by positivity
  have hle : P ^ 4 * gz ^ 2 ≤ P ^ 4 * (gz * k) ^ 2 := by
    have h1 : (P ^ 4 * gz ^ 2) * 1 ≤ (P ^ 4 * gz ^ 2) * k ^ 2 :=
      mul_le_mul_of_nonneg_left hk2 hP4gz2
    have hr : (P ^ 4 * gz ^ 2) * k ^ 2 = P ^ 4 * (gz * k) ^ 2 := by ring
    linarith only [h1, hr]
  have hP2pos : 0 < P ^ 2 := by positivity
  have hlt : P ^ 2 * (gz ^ 2 * P ^ 2) < P ^ 2 * (289 * F ^ 4 * Q ^ 3) := by
    have hr1 : P ^ 2 * (gz ^ 2 * P ^ 2) = P ^ 4 * gz ^ 2 := by ring
    have hr2 : P ^ 2 * (289 * F ^ 4 * Q ^ 3) = 289 * F ^ 4 * P ^ 2 * Q ^ 3 := by ring
    linarith only [hle, hbound, hr1, hr2]
  exact lt_of_mul_lt_mul_left hlt (le_of_lt hP2pos)

#print axioms cota_reforzada_P_gz_c2

end CuadradosMagicos3x3.Nivel3
