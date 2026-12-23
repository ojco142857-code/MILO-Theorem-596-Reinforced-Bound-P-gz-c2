import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Teorema596CotaReforzadaPGzC2

namespace MILO.Teorema596

open CuadradosMagicos3x3.Nivel3

/-!
# Teorema #596 de MILO (`cota_reforzada_P_gz_c2`) — Verificación ampliada

Contiene cinco motores estructurales y el Teorema Maestro alrededor de
`cota_reforzada_P_gz_c2` (`FORMAL_N3/AuditoriaSeccion8_10.lean`, líneas 149–180, Sección `8.10`):

1. `consecuencias_positividad_y_cota_lineal_596`: positividad forzada `0 < Q ∧ F ≠ 0`,
   recuperación de `P^2 < 289 * F^4 * Q^3` cuando `gz ≠ 0`, y cota lineal exacta
   `|gz * P| < 17 * F^2 * |q0|^3` cuando `Q = q0^2`.
2. `principio_compresion_universal_y_cofactor_596`: generalización con cota arbitraria `C : ℤ`
   y solo `P ≠ 0` (`P^4 * (gz * k)^2 < C * P^2 → k^2 * gz^2 * P^2 < C`), mostrando la
   compresión adicional por el cofactor `k = KA / gz` (`4 * gz^2 * P^2 < C` si `2 ≤ |k|`).
3. `cierre_por_saturacion_gz_596`: criterio directo de exclusión en `c = 2`: si
   `289 * F^4 * Q^3 ≤ gz^2 * P^2`, no existe `KA ≠ 0` múltiplo de `gz` que satisfaga
   `P^4 * KA^2 < 289 * F^4 * P^2 * Q^3`.
4. `puente_completo_divisibilidad_y_cota_c2_596`: encadena la ecuación bruta de `c = 2`
   (`P^2 * KA = F^2 * (...)`, `IsCoprime gz (P^2)`, `gz ∣ A1`, `gz ∣ z0`) directamente con
   `cota_reforzada_P_gz_c2` para deducir `gz^2 * P^2 < 289 * F^4 * Q^3`.
5. `necesidad_hipotesis_y_testigos_596`: testigos exactos que muestran la necesidad de
   `KA ≠ 0` (`KA = 0, gz = 20`), la necesidad de `gz ∣ KA` (`KA = 1, gz = 20`), y la
   optimalidad fronteriza en `Q = F = 1` (`4^2 * 4^2 = 256 < 289` vs `17^2 * 1^2 = 289`).
-/

/-! ### Motor 1: Positividad forzada (`0 < Q`, `F ≠ 0`) y cota lineal cuando `Q = q0^2` -/

theorem consecuencias_positividad_y_cota_lineal_596
    (gz P F Q KA : ℤ)
    (hP : 0 < P) (hKA : KA ≠ 0) (hgzKA : gz ∣ KA)
    (hbound : P ^ 4 * KA ^ 2 < 289 * F ^ 4 * P ^ 2 * Q ^ 3) :
    0 < Q ∧ F ≠ 0 ∧
    (gz ≠ 0 → P ^ 2 < 289 * F ^ 4 * Q ^ 3) ∧
    (∀ q0 : ℤ, Q = q0 ^ 2 → |gz * P| < 17 * F ^ 2 * |q0| ^ 3) := by
  have hmain : gz ^ 2 * P ^ 2 < 289 * F ^ 4 * Q ^ 3 :=
    cota_reforzada_P_gz_c2 gz P F Q KA hP hKA hgzKA hbound
  have hnonneg : 0 ≤ gz ^ 2 * P ^ 2 := by positivity
  have hrhs_pos : 0 < 289 * F ^ 4 * Q ^ 3 := lt_of_le_of_lt hnonneg hmain
  have hFne : F ≠ 0 := by
    intro h0; subst h0; norm_num at hrhs_pos
  have hQpos : 0 < Q := by
    by_contra hle
    have hQ0 : Q ≤ 0 := by omega
    have hQ3 : Q ^ 3 ≤ 0 := by nlinarith [sq_nonneg Q]
    have hF4 : 0 ≤ 289 * F ^ 4 := by positivity
    have : 289 * F ^ 4 * Q ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hF4 hQ3
    linarith
  refine ⟨hQpos, hFne, ?_, ?_⟩
  · intro hgz
    have hgz2 : 1 ≤ gz ^ 2 := by
      rcases lt_or_gt_of_ne hgz with h | h <;> nlinarith
    have hP2 : 0 < P ^ 2 := by positivity
    nlinarith
  · intro q0 hQeq
    have hsq : |gz * P| ^ 2 < (17 * F ^ 2 * |q0| ^ 3) ^ 2 := by
      have h1 : |gz * P| ^ 2 = gz ^ 2 * P ^ 2 := by
        rw [sq_abs]; ring
      have h2 : (17 * F ^ 2 * |q0| ^ 3) ^ 2 = 289 * F ^ 4 * Q ^ 3 := by
        have hq : |q0| ^ 2 = q0 ^ 2 := sq_abs q0
        rw [hQeq]
        calc
          (17 * F ^ 2 * |q0| ^ 3) ^ 2 = 289 * F ^ 4 * (|q0| ^ 2) ^ 3 := by ring
          _ = 289 * F ^ 4 * (q0 ^ 2) ^ 3 := by rw [hq]
      rw [h1, h2]; exact hmain
    have hrhs_nn : 0 ≤ 17 * F ^ 2 * |q0| ^ 3 := by positivity
    nlinarith [abs_nonneg (gz * P)]

/-! ### Motor 2: Principio universal de compresión (`P ≠ 0`, cota general `C` y cofactor `k`) -/

theorem principio_compresion_universal_y_cofactor_596
    (gz P C k : ℤ)
    (hP : P ≠ 0) (hk : k ≠ 0)
    (hbound : P ^ 4 * (gz * k) ^ 2 < C * P ^ 2) :
    k ^ 2 * gz ^ 2 * P ^ 2 < C ∧
    gz ^ 2 * P ^ 2 < C ∧
    (2 ≤ |k| → 4 * gz ^ 2 * P ^ 2 < C) := by
  have hP2pos : 0 < P ^ 2 := sq_pos_of_ne_zero hP
  have h1 : k ^ 2 * gz ^ 2 * P ^ 2 < C := by
    have hlt : P ^ 2 * (k ^ 2 * gz ^ 2 * P ^ 2) < P ^ 2 * C := by
      have hr1 : P ^ 2 * (k ^ 2 * gz ^ 2 * P ^ 2) = P ^ 4 * (gz * k) ^ 2 := by ring
      have hr2 : P ^ 2 * C = C * P ^ 2 := by ring
      linarith only [hbound, hr1, hr2]
    exact lt_of_mul_lt_mul_left hlt (le_of_lt hP2pos)
  have hk2 : 1 ≤ k ^ 2 := by
    rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
  have hgz2P2 : 0 ≤ gz ^ 2 * P ^ 2 := by positivity
  have h2 : gz ^ 2 * P ^ 2 < C := by nlinarith
  refine ⟨h1, h2, ?_⟩
  intro hk2abs
  have hk4 : 4 ≤ k ^ 2 := by
    have hsq : |k| ^ 2 = k ^ 2 := sq_abs k
    nlinarith
  nlinarith

/-! ### Motor 3: Criterio directo de cierre por saturación de `gz * P` -/

theorem cierre_por_saturacion_gz_596
    (gz P F Q KA : ℤ)
    (hP : 0 < P) (hKA : KA ≠ 0) (hgzKA : gz ∣ KA)
    (hsat : 289 * F ^ 4 * Q ^ 3 ≤ gz ^ 2 * P ^ 2)
    (hbound : P ^ 4 * KA ^ 2 < 289 * F ^ 4 * P ^ 2 * Q ^ 3) :
    False := by
  have hlt := cota_reforzada_P_gz_c2 gz P F Q KA hP hKA hgzKA hbound
  linarith

/-! ### Motor 4: Puente completo desde la ecuación bruta de `c = 2` hasta la cota reforzada -/

theorem puente_completo_divisibilidad_y_cota_c2_596
    (gz P F Q S ut B1 w0m z0 I A1 KA eta sd : ℤ)
    (hP : 0 < P) (hKA : KA ≠ 0)
    (hcop : IsCoprime gz (P ^ 2))
    (hA1 : gz ∣ A1) (hz0 : gz ∣ z0)
    (hKA_eq : P ^ 2 * KA = F ^ 2 * (eta * S * A1 + 2 * F * z0 * ut * B1 + 4 * sd * w0m * z0 * I))
    (hbound : P ^ 4 * KA ^ 2 < 289 * F ^ 4 * P ^ 2 * Q ^ 3) :
    gz ∣ KA ∧ gz ^ 2 * P ^ 2 < 289 * F ^ 4 * Q ^ 3 := by
  have hRHS : gz ∣ F ^ 2 * (eta * S * A1 + 2 * F * z0 * ut * B1 + 4 * sd * w0m * z0 * I) := by
    rcases hA1 with ⟨a1, rfl⟩
    rcases hz0 with ⟨z1, rfl⟩
    refine ⟨F ^ 2 * (eta * S * a1 + 2 * F * z1 * ut * B1 + 4 * sd * w0m * z1 * I), by ring⟩
  have hgzKA : gz ∣ KA := hcop.dvd_of_dvd_mul_left (hKA_eq ▸ hRHS)
  exact ⟨hgzKA, cota_reforzada_P_gz_c2 gz P F Q KA hP hKA hgzKA hbound⟩

/-! ### Motor 5: Necesidad de hipótesis y optimalidad fronteriza -/

theorem necesidad_hipotesis_y_testigos_596 :
    -- (1) Sin `KA ≠ 0`: `(gz, P, F, Q, KA) = (20, 1, 1, 1, 0)` viola `gz^2 * P^2 < 289 * F^4 * Q^3`
    (0 < (1 : ℤ) ∧ (20 : ℤ) ∣ 0 ∧
      (1 : ℤ) ^ 4 * (0 : ℤ) ^ 2 < 289 * (1 : ℤ) ^ 4 * (1 : ℤ) ^ 2 * (1 : ℤ) ^ 3 ∧
      ¬ ((20 : ℤ) ^ 2 * (1 : ℤ) ^ 2 < 289 * (1 : ℤ) ^ 4 * (1 : ℤ) ^ 3)) ∧
    -- (2) Sin `gz ∣ KA`: `(gz, P, F, Q, KA) = (20, 1, 1, 1, 1)` viola la conclusión
    (0 < (1 : ℤ) ∧ (1 : ℤ) ≠ 0 ∧ ¬ ((20 : ℤ) ∣ 1) ∧
      (1 : ℤ) ^ 4 * (1 : ℤ) ^ 2 < 289 * (1 : ℤ) ^ 4 * (1 : ℤ) ^ 2 * (1 : ℤ) ^ 3 ∧
      ¬ ((20 : ℤ) ^ 2 * (1 : ℤ) ^ 2 < 289 * (1 : ℤ) ^ 4 * (1 : ℤ) ^ 3)) ∧
    -- (3) Testigo admisible óptimo en `F = Q = 1`: `(gz, P, KA) = (4, 4, 4)` da `256 < 289`,
    --     mientras `17^2 = 289` satura la frontera
    ((4 : ℤ) ^ 2 * (4 : ℤ) ^ 2 < 289 * (1 : ℤ) ^ 4 * (1 : ℤ) ^ 3 ∧
      (17 : ℤ) ^ 2 * (1 : ℤ) ^ 2 = 289 * (1 : ℤ) ^ 4 * (1 : ℤ) ^ 3) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num⟩⟩

/-! ### Teorema Maestro del paquete #596 -/

theorem teorema_596_maestro :
    (∀ gz P F Q KA : ℤ, 0 < P → KA ≠ 0 → gz ∣ KA →
      P ^ 4 * KA ^ 2 < 289 * F ^ 4 * P ^ 2 * Q ^ 3 →
      gz ^ 2 * P ^ 2 < 289 * F ^ 4 * Q ^ 3) ∧
    (∀ gz P F Q KA : ℤ, 0 < P → KA ≠ 0 → gz ∣ KA →
      289 * F ^ 4 * Q ^ 3 ≤ gz ^ 2 * P ^ 2 →
      P ^ 4 * KA ^ 2 < 289 * F ^ 4 * P ^ 2 * Q ^ 3 → False) ∧
    (∀ gz P F Q S ut B1 w0m z0 I A1 KA eta sd : ℤ,
      0 < P → KA ≠ 0 → IsCoprime gz (P ^ 2) → gz ∣ A1 → gz ∣ z0 →
      P ^ 2 * KA = F ^ 2 * (eta * S * A1 + 2 * F * z0 * ut * B1 + 4 * sd * w0m * z0 * I) →
      P ^ 4 * KA ^ 2 < 289 * F ^ 4 * P ^ 2 * Q ^ 3 →
      gz ∣ KA ∧ gz ^ 2 * P ^ 2 < 289 * F ^ 4 * Q ^ 3) :=
  ⟨cota_reforzada_P_gz_c2,
   cierre_por_saturacion_gz_596,
   puente_completo_divisibilidad_y_cota_c2_596⟩

#print axioms cota_reforzada_P_gz_c2
#print axioms consecuencias_positividad_y_cota_lineal_596
#print axioms principio_compresion_universal_y_cofactor_596
#print axioms cierre_por_saturacion_gz_596
#print axioms puente_completo_divisibilidad_y_cota_c2_596
#print axioms necesidad_hipotesis_y_testigos_596
#print axioms teorema_596_maestro

end MILO.Teorema596
