# Teorema #596 de MILO — Refuerzo Cuadrático por $g_z^2$ de la Cota Universal de $P$ (`cota_reforzada_P_gz_c2`)

**Proyecto:** MILO — Cuadrados Mágicos de Cuadrados $3 \times 3$ (Nivel Triprimo $N_3$, Sección `8.10`)  
**Autor:** Guillermo Antonio Rojas Avilés — Honda, Tolima, Colombia ([https://cuadradosmagicos3x3.com/](https://cuadradosmagicos3x3.com/))  
**Identificador Lean 4:** `CuadradosMagicos3x3.Nivel3.cota_reforzada_P_gz_c2`  
**Fuente en el proyecto:** `FORMAL_N3/AuditoriaSeccion8_10.lean` (líneas 149–180)  
**Verificación formal:** Lean `4.36.0` + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar) + SymPy `1.14.0` (`ALL_OK`).

---

## Español

### Enunciado del Teorema #596

Para cualesquiera enteros $g_z, P, F, Q, K_A \in \mathbb{Z}$, si $P > 0$, $K_A \neq 0$, $g_z \mid K_A$ y $P^4 K_A^2 < 289 F^4 P^2 Q^3$, entonces:

$$g_z^2 P^2 < 289 F^4 Q^3.$$

### Motores estructurales certificados en este paquete

1. **Motor 1 (`consecuencias_positividad_y_cota_lineal_596`):** Deduce $Q > 0$, $F \neq 0$, $P^2 < 289 F^4 Q^3$ (cuando $g_z \neq 0$) y la cota lineal exacta $|g_z P| < 17 F^2 |q_0|^3$ cuando $Q = q_0^2$.
2. **Motor 2 (`principio_compresion_universal_y_cofactor_596`):** Generaliza la compresión a cualquier cota $C \in \mathbb{Z}$ con solo $P \neq 0$, reteniendo el cofactor $k = K_A / g_z$ ($k^2 g_z^2 P^2 < C$, y $4 g_z^2 P^2 < C$ si $|k| \ge 2$).
3. **Motor 3 (`cierre_por_saturacion_gz_596`):** Criterio directo de imposibilidad cuando $289 F^4 Q^3 \le g_z^2 P^2$.
4. **Motor 4 (`puente_completo_divisibilidad_y_cota_c2_596`):** Encadena la ecuación bruta de $c = 2$ ($P^2 K_A = F^2(\dots)$) con $\gcd(g_z, P^2) = 1$, $g_z \mid A_1$, $g_z \mid z_0$ para obtener $g_z \mid K_A$ y $g_z^2 P^2 < 289 F^4 Q^3$.
5. **Motor 5 (`necesidad_hipotesis_y_testigos_596`):** Contraejemplos exactos sin $K_A \neq 0$ ($(20,1,1,1,0)$) y sin $g_z \mid K_A$ ($(20,1,1,1,1)$), más la frontera óptima $256 < 289 = 17^2$ en $F = Q = 1$.

### Delimitación honesta del alcance

El Teorema `#596` certifica incondicionalmente el refuerzo cuadrático $g_z^2 P^2 < 289 F^4 Q^3$ en el régimen $c = 2$ con $q$ central (Sección `8.10`). No cierra por sí solo la totalidad de $N_3$ ni resuelve el problema global $9/9$ para centros con $\omega(E) \ge 4$.

---

## English

### Statement of Theorem #596

For any integers $g_z, P, F, Q, K_A \in \mathbb{Z}$, if $P > 0$, $K_A \neq 0$, $g_z \mid K_A$, and $P^4 K_A^2 < 289 F^4 P^2 Q^3$, then $g_z^2 P^2 < 289 F^4 Q^3$.

### Highlights and Certified Structural Engines

- **Forced positivity & linear bound:** Proves $Q > 0$, $F \neq 0$, $P^2 < 289 F^4 Q^3$ (for $g_z \neq 0$), and $|g_z P| < 17 F^2 |q_0|^3$ when $Q = q_0^2$.
- **Universal compression & cofactor refinement:** Extends to arbitrary bound $C \in \mathbb{Z}$ under $P \neq 0$, giving $k^2 g_z^2 P^2 < C$ and a $4\times$ tighter bound when $|k| \ge 2$.
- **Saturation closure, $c = 2$ bridge & sharpness:** Yields immediate contradiction when $g_z^2 P^2 \ge 289 F^4 Q^3$, connects directly to the raw $c = 2$ equation for $P^2 K_A$, and certifies counterexamples and the tight $256 < 289$ boundary.
- **Honest scope:** Certifies a quadratic compression bound in $c = 2$ (Section `8.10`); does not by itself close all of $N_3$ or $9/9$ for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_596.pdf` / `Articulo_Cientifico_Teorema_596.tex`
2. `Demostracion_Completa_Teorema_596.pdf` / `Demostracion_Completa_Teorema_596.tex`
3. `README.md`
4. `Teorema596CotaReforzadaPGzC2.lean` (extracto fiel y autocontenido del Teorema `#596`)
5. `Teorema596CotaReforzadaPGzC2Verificado.lean` (Motores 1–5 + `teorema_596_maestro` + `#print axioms`)
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`
