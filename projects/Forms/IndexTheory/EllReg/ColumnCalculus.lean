import IndexTheory.Analysis.GlobalParametrixWeakHeat
import IndexTheory.Analysis.BundleGaussianPolynomial
import IndexTheory.EllReg.GaussTime
import IndexTheory.EllReg.ParamIntegral

/-!
# Calculus of the cut-off Gaussian column in its centre

For a cut-off Gaussian column `P s p a = bundleGaussianPolynomial 4 (e p) (χ² • C p a ·) N s` on a
four-dimensional manifold we write the column, its time derivative and its heat residual with the
Gaussian factor `gaussTime` extended by zero to `s ≤ 0`:
`colExt`, `dcolExt`, `resExt`. They are jointly smooth in `(s, (p, a), x)` on the open set where
`p ∈ V` and either `s > 0` or `e p x > 0` (`contMDiffOn_colExt`, `contMDiffOn_resExt`).

The time-integrated residual, read in the form-bundle trivialization at a base point `c`,
`qCoord z = ∫_{(0,1]} (residual at time s, centre z.1, point z.2) ds`, is
* smooth where the energy is positive (`contMDiffOn_qCoord_far`), and
* equal to `-(4π)^{-2} (∫ s^{N-2} gaussCut (e/s) ds) • (last source)` where the residual is the last
  source (`qCoord_eq_near`).
-/

noncomputable section

open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace EllReg

section Coefficients

theorem natCast_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

/-- Scalar coefficient of the `k`-th column term. -/
def colCoef (k : ℕ) (s E : ℝ) : ℝ := ((4 * Real.pi)⁻¹) ^ 2 * (s ^ k * gaussTime 2 s E)

/-- Scalar coefficient of the `k`-th term of the time derivative of the column. -/
def dcolCoef (k : ℕ) (s E : ℝ) : ℝ :=
  ((4 * Real.pi)⁻¹) ^ 2 * ((E / 2 * gaussTime 4 s E - 2 * gaussTime 3 s E) * s ^ k +
    gaussTime 2 s E * ((k : ℝ) * s ^ (k - 1)))

theorem contDiffOn_colCoef (k : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => colCoef k q.1 q.2) {q | 0 < q.1 ∨ 0 < q.2} :=
  contDiffOn_const.mul ((contDiffOn_fst.pow k).mul (contDiffOn_gaussTime 2))

theorem contDiffOn_dcolCoef (k : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => dcolCoef k q.1 q.2) {q | 0 < q.1 ∨ 0 < q.2} := by
  refine contDiffOn_const.mul (ContDiffOn.add ?_ ?_)
  · exact (((contDiffOn_snd.div_const 2).mul (contDiffOn_gaussTime 4)).sub
      (contDiffOn_const.mul (contDiffOn_gaussTime 3))).mul (contDiffOn_fst.pow k)
  · exact (contDiffOn_gaussTime 2).mul (contDiffOn_const.mul (contDiffOn_fst.pow (k - 1)))

theorem gauss4_eq {s : ℝ} (hs : 0 < s) :
    (4 * Real.pi * s) ^ (-(4 : ℝ) / 2) = ((4 * Real.pi)⁻¹) ^ 2 * (s⁻¹) ^ 2 := by
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, mul_pow, mul_inv, inv_pow, inv_pow]

theorem colCoef_of_pos (k : ℕ) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    colCoef k s E = (4 * Real.pi * s) ^ (-(4 : ℝ) / 2) * Real.exp (-E / (2 * s)) * s ^ k := by
  rw [colCoef, gaussTime_of_pos 2 hs, gauss4_eq hs]
  ring

theorem dcolCoef_of_pos (k : ℕ) {s : ℝ} (hs : 0 < s) (E : ℝ) :
    dcolCoef k s E = (4 * Real.pi * s) ^ (-(4 : ℝ) / 2) * Real.exp (-E / (2 * s)) *
      ((E / (2 * s ^ 2) - 4 / (2 * s)) * s ^ k + (k : ℝ) * s ^ (k - 1)) := by
  rw [dcolCoef, gaussTime_of_pos 2 hs, gaussTime_of_pos 3 hs, gaussTime_of_pos 4 hs,
    gauss4_eq hs]
  field_simp
  ring

end Coefficients

section Column

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable (χ : M → ℝ) (e : M → M → ℝ)
  (C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)
  (N : ℕ)

/-- The cut-off Gaussian column, extended by zero to `s ≤ 0`. -/
def colExt (s : ℝ) (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ :=
  ∑ k ∈ Finset.range (N + 1), colCoef k s (e p x) • (χ x ^ 2 • C p a k x)

/-- The time derivative of the cut-off Gaussian column, extended by zero to `s ≤ 0`. -/
def dcolExt (s : ℝ) (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ :=
  ∑ k ∈ Finset.range (N + 1), dcolCoef k s (e p x) • (χ x ^ 2 • C p a k x)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem colExt_of_pos (hn : (Module.finrank ℝ E : ℝ) = 4) {s : ℝ} (hs : 0 < s) (p : M)
    (a : E [⋀^Fin m]→L[ℝ] ℝ) :
    colExt χ e C N s p a = bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
      (fun j y => χ y ^ 2 • C p a j y) N s := by
  funext x
  rw [colExt, bundleGaussianPolynomial, hn, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [colCoef_of_pos k hs]
  simp only [smul_smul]
  congr 1
  ring

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem dcolExt_of_pos (hn : (Module.finrank ℝ E : ℝ) = 4) {s : ℝ} (hs : 0 < s) (p : M)
    (a : E [⋀^Fin m]→L[ℝ] ℝ) (x : M) :
    dcolExt χ e C N s p a x =
      ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-e p x / (2 * s))) •
        ((e p x / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • (χ x ^ 2 • C p a k x)) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ x ^ 2 • C p a k x)) := by
  rw [dcolExt, hn, eq_comm]
  simp only [Finset.smul_sum, smul_add, smul_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← add_smul, dcolCoef_of_pos k hs]
  congr 1
  ring

/-- The open set of `((s, (p, a)), x)` on which the extended column is smooth. -/
def colDom (V : Set M) : Set ((ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M) :=
  {z | z.1.2.1 ∈ V ∧ (0 < z.1.1 ∨ 0 < e z.1.2.1 z.2)}

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
variable {e} in
theorem isOpen_colDom {V : Set M} (hV : IsOpen V)
    (he : ContinuousOn (Function.uncurry e) (V ×ˢ univ)) :
    IsOpen (colDom (m := m) (E := E) e V) := by
  have hO : IsOpen {z : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M | z.1.2.1 ∈ V} :=
    hV.preimage (continuous_fst.snd.fst)
  have hc : ContinuousOn (fun z : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M =>
      (z.1.1, e z.1.2.1 z.2)) {z | z.1.2.1 ∈ V} := by
    refine continuous_fst.fst.continuousOn.prodMk ?_
    exact he.comp (continuous_fst.snd.fst.prodMk continuous_snd).continuousOn
      (fun z hz => ⟨hz, mem_univ _⟩)
  have ht : IsOpen {q : ℝ × ℝ | 0 < q.1 ∨ 0 < q.2} :=
    show IsOpen ({q : ℝ × ℝ | 0 < q.1} ∪ {q | 0 < q.2}) from
      (isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_const continuous_snd)
  exact hc.isOpen_inter_preimage hO ht

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
variable {χ e C} in
private theorem contMDiffOn_coef_comp {V : Set M}
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    {c : ℝ × ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c {q | 0 < q.1 ∨ 0 < q.2}) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E))
      𝓘(ℝ, ℝ) ∞ (fun z : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M => c (z.1.1, e z.1.2.1 z.2))
      (colDom e V) := by
  have hpair : ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E))
      𝓘(ℝ, ℝ × ℝ) ∞ (fun z : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M => (z.1.1, e z.1.2.1 z.2))
      (colDom e V) := by
    refine contMDiff_fst.fst.contMDiffOn.prodMk_space ?_
    exact he.comp (contMDiff_fst.snd.fst.prodMk contMDiff_snd).contMDiffOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  intro z hz
  exact (hc _ hz.2).comp_contMDiffWithinAt (hpair z hz) (fun w hw => hw.2)

variable {χ e C} in
/-- **The extended column is jointly smooth.** -/
theorem contMDiffOn_colExt {V : Set M}
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M =>
        (⟨z.2, colExt χ e C N z.1.1 z.1.2.1 z.1.2.2 z.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (colDom e V) := by
  have hproj : ContMDiff ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E))
      ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E)) ∞
      (fun z : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M => ((z.1.2.1, z.1.2.2), z.2)) :=
    (contMDiff_fst.snd.fst.prodMk contMDiff_fst.snd.snd).prodMk contMDiff_snd
  refine ContMDiffOn.sum_bundle contMDiffOn_snd _ (fun k _ => ?_)
  refine ContMDiffOn.smul_bundle (contMDiffOn_coef_comp he (contDiffOn_colCoef k)) ?_
  exact (hβ k).comp hproj.contMDiffOn (fun z hz => ⟨⟨hz.1, mem_univ _⟩, mem_univ _⟩)

variable {χ e C} in
/-- **The extended time derivative of the column is jointly smooth.** -/
theorem contMDiffOn_dcolExt {V : Set M}
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M =>
        (⟨z.2, dcolExt χ e C N z.1.1 z.1.2.1 z.1.2.2 z.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (colDom e V) := by
  have hproj : ContMDiff ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E))
      ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E)) ∞
      (fun z : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M => ((z.1.2.1, z.1.2.2), z.2)) :=
    (contMDiff_fst.snd.fst.prodMk contMDiff_fst.snd.snd).prodMk contMDiff_snd
  refine ContMDiffOn.sum_bundle contMDiffOn_snd _ (fun k _ => ?_)
  refine ContMDiffOn.smul_bundle (contMDiffOn_coef_comp he (contDiffOn_dcolCoef k)) ?_
  exact (hβ k).comp hproj.contMDiffOn (fun z hz => ⟨⟨hz.1, mem_univ _⟩, mem_univ _⟩)

end Column

end EllReg

end IndexTheory

namespace IndexTheory

namespace EllReg

section Residual

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
  (χ : M → ℝ) (e : M → M → ℝ)
  (C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ)
  (N : ℕ)

/-- The heat generator `L = Δ_raw − K` on degree-`m` sections. -/
def formGen (σ : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ :=
  rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x)

/-- The heat residual `∂ₛP − L P` of the extended column. -/
def resExt (s : ℝ) (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (x : M) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ :=
  dcolExt χ e C N s p a x - formGen g K (colExt χ e C N s p a) x

variable {g K} in
/-- The heat generator preserves joint smoothness in a manifold parameter. -/
theorem contMDiffOn_formGen_param {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
    {U : Set (P × M)} (hU : IsOpen U)
    {σ : P → ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : P × M => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) U) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : P × M => (⟨z.2, formGen g K (σ z.1) z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun q : M => TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ))) U := by
  have h1 : IsManifold IP 1 P := IsManifold.of_le (n := ∞) (by norm_num)
  have hΔ := contMDiffOn_rawBundleConnLap_partial (IP := IP) g
    ((LeviCivita g).alternating m) inferInstance hU (σ := σ) hσ
  have hKs : ContMDiff (IP.prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, (E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))) ∞
      (fun z : P × M => (⟨z.2, K z.2⟩ : TotalSpace
        ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ))
        (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))) :=
    K.contMDiff.comp contMDiff_snd
  have hpot := hKs.contMDiffOn.clm_bundle_apply (F₂ := E [⋀^Fin m]→L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) hσ
  have h := hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hpot)
  simpa only [formGen, neg_one_smul, ← sub_eq_add_neg] using h

variable {g K χ e C} in
/-- **The extended heat residual is jointly smooth.** -/
theorem contMDiffOn_resExt {V : Set M} (hV : IsOpen V)
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M =>
        (⟨z.2, resExt g K χ e C N z.1.1 z.1.2.1 z.1.2.2 z.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      (colDom e V) := by
  have hcol := contMDiffOn_colExt N he hβ
  have hgen := contMDiffOn_formGen_param (g := g) (K := K)
    (IP := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)))
    (isOpen_colDom hV he.continuousOn)
    (σ := fun w x => colExt χ e C N w.1 w.2.1 w.2.2 x) hcol
  have h := (contMDiffOn_dcolExt N he hβ).add_bundle
    ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hgen)
  simpa only [resExt, neg_one_smul, ← sub_eq_add_neg] using h

/-- The form-bundle trivialization at `c`. -/
abbrev formTriv (c : M) :=
  trivializationAt (E [⋀^Fin m]→L[ℝ] ℝ)
    (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) c

/-- The time-integrated heat residual of the column with centre `z.1.1` and input `z.1.2`, at
the point `z.2`, read in the form-bundle trivialization at `c`. -/
def qCoord (c : M) (z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M) : E [⋀^Fin m]→L[ℝ] ℝ :=
  ∫ s in Ioc (0 : ℝ) 1, (formTriv (m := m) (E := E) c ⟨z.2, resExt g K χ e C N s z.1.1 z.1.2 z.2⟩).2

/-- A smooth cutoff in time, equal to one on `[0, 1]` and vanishing off `[-1, 2]`. -/
def timeCut (s : ℝ) : ℝ := Real.smoothTransition (s + 1) * Real.smoothTransition (2 - s)

theorem contDiff_timeCut : ContDiff ℝ ∞ timeCut :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem timeCut_eq_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : timeCut s = 1 := by
  rw [timeCut, Real.smoothTransition.one_of_one_le (by linarith [hs.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hs.2]), one_mul]

theorem timeCut_eq_zero {s : ℝ} (hs : s ∉ Icc (-1 : ℝ) 2) : timeCut s = 0 := by
  rw [timeCut]
  rcases not_and_or.mp hs with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith [not_le.mp h]), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - s) (by linarith [not_le.mp h]), mul_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem isOpen_farSet (c : M) {V : Set M} (hV : IsOpen V) {e : M → M → ℝ}
    (he : ContinuousOn (Function.uncurry e) (V ×ˢ univ)) :
    IsOpen {z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M | z.1.1 ∈ V ∧ 0 < e z.1.1 z.2 ∧
      z.2 ∈ (formTriv (m := m) (E := E) c).baseSet} := by
  have h1 : IsOpen {z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M | z.1.1 ∈ V ∧
      z.2 ∈ (formTriv (m := m) (E := E) c).baseSet} :=
    (hV.preimage continuous_fst.fst).inter
      ((formTriv (m := m) (E := E) c).open_baseSet.preimage continuous_snd)
  have hc : ContinuousOn (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => e z.1.1 z.2)
      {z | z.1.1 ∈ V ∧ z.2 ∈ (formTriv (m := m) (E := E) c).baseSet} :=
    he.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  have h2 := hc.isOpen_inter_preimage h1 (t := Ioi (0 : ℝ)) isOpen_Ioi
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h3⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, h2, h3⟩

variable {g K χ e C} in
/-- **Away from the diagonal the time-integrated residual is smooth.** -/
theorem contMDiffOn_qCoord_far (c : M) {V : Set M} (hV : IsOpen V)
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) :
    ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ) ∞ (qCoord g K χ e C N c)
      {z | z.1.1 ∈ V ∧ 0 < e z.1.1 z.2 ∧ z.2 ∈ (formTriv (m := m) (E := E) c).baseSet} := by
  have hres := contMDiffOn_resExt (g := g) (K := K) N hV he hβ
  have hcoord : ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod
      𝓘(ℝ, E)) 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ) ∞
      (fun w : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M =>
        (formTriv (m := m) (E := E) c ⟨w.2, resExt g K χ e C N w.1.1 w.1.2.1 w.1.2.2 w.2⟩).2)
      (colDom e V ∩ {w | w.2 ∈ (formTriv (m := m) (E := E) c).baseSet}) := by
    have hmaps : MapsTo (fun w : (ℝ × (M × (E [⋀^Fin m]→L[ℝ] ℝ))) × M =>
        (⟨w.2, resExt g K χ e C N w.1.1 w.1.2.1 w.1.2.2 w.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
        (colDom e V ∩ {w | w.2 ∈ (formTriv (m := m) (E := E) c).baseSet}) (formTriv (m := m) (E := E) c).source :=
      fun w hw => (formTriv (m := m) (E := E) c).mem_source.mpr hw.2
    exact ((Trivialization.contMDiffOn_iff hmaps).mp (hres.mono inter_subset_left)).2
  let O : Set ((M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M) :=
    {z | z.1.1 ∈ V ∧ 0 < e z.1.1 z.2 ∧ z.2 ∈ (formTriv (m := m) (E := E) c).baseSet}
  have hO : IsOpen O := isOpen_farSet c hV he.continuousOn
  let h : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M → ℝ → E [⋀^Fin m]→L[ℝ] ℝ := fun z s =>
    timeCut s • (formTriv (m := m) (E := E) c ⟨z.2, resExt g K χ e C N s z.1.1 z.1.2 z.2⟩).2
  have hh : ContMDiffOn (((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ) ∞ ↿h (O ×ˢ univ) := by
    have hre : ContMDiff (((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ))
        ((𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))).prod 𝓘(ℝ, E)) ∞
        (fun q : ((M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M) × ℝ => ((q.2, q.1.1), q.1.2)) :=
      (contMDiff_snd.prodMk contMDiff_fst.fst).prodMk contMDiff_fst.snd
    have hc2 := hcoord.comp hre.contMDiffOn
      (fun q (hq : q ∈ O ×ˢ (univ : Set ℝ)) => ⟨⟨hq.1.1, Or.inr hq.1.2.1⟩, hq.1.2.2⟩)
    have ht : ContMDiff (((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, ℝ) ∞ (fun q : ((M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M) × ℝ => timeCut q.2) :=
      contDiff_timeCut.contMDiff.comp contMDiff_snd
    exact ht.contMDiffOn.smul hc2
  have hf : LocallyIntegrable (fun s : ℝ => (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) s)
      volume :=
    (locallyIntegrable_const _).indicator measurableSet_Ioc
  have hint := contMDiffOn_integral_smul hf hO (isCompact_Icc (a := (-1 : ℝ)) (b := 2))
    (fun z _ s hs => by simp only [h, timeCut_eq_zero hs, zero_smul]) hh
  refine hint.congr (fun z _ => ?_)
  rw [qCoord, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem hs, h, timeCut_eq_one (Ioc_subset_Icc_self hs), one_smul]
  · simp only [indicator_of_notMem hs, zero_smul]

variable {g K χ e C N} in
theorem resExt_of_pos (hn : (Module.finrank ℝ E : ℝ) = 4) {s : ℝ} (hs : 0 < s) (p : M)
    (a : E [⋀^Fin m]→L[ℝ] ℝ) (x : M) :
    resExt g K χ e C N s p a x =
      ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-e p x / (2 * s))) •
        ((e p x / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • (χ x ^ 2 • C p a k x)) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ x ^ 2 • C p a k x)) -
      (rawBundleConnLap g ((LeviCivita g).alternating m)
          (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
            (fun j y => χ y ^ 2 • C p a j y) N s) x -
        K x (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
          (fun j y => χ y ^ 2 • C p a j y) N s x)) := by
  rw [resExt, dcolExt_of_pos χ e C N hn hs, formGen, colExt_of_pos χ e C N hn hs]

omit [FiniteDimensional ℝ E] in
/-- The scalar factor of the last source, read with the extended Gaussian. -/
theorem lastSource_coef_eq (hn : (Module.finrank ℝ E : ℝ) = 4) {N : ℕ} (hN : 2 ≤ N)
    {s : ℝ} (hs : 0 < s) {E₀ : ℝ} (hE : 0 ≤ E₀) :
    -((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-E₀ / (2 * s))) * s ^ N =
      -(((4 * Real.pi)⁻¹) ^ 2 * (s ^ (N - 2) * gaussCut (E₀ / s))) := by
  rw [hn, gauss4_eq hs, gaussCut_div hE hs]
  have hsN : s ^ N = s ^ (N - 2) * s ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hN]
  rw [hsN]
  field_simp

variable {g K χ e C} in
/-- **Near the diagonal the time-integrated residual is a `C^{N-2}` function of the energy times
the last source.** -/
theorem qCoord_eq_near (hn : (Module.finrank ℝ E : ℝ) = 4) (hN : 2 ≤ N) (c : M)
    {W : Set (M × M)}
    (hnear : ∀ z ∈ W, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
      ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e z.1 z.2 / (2 * s))) •
        ((e z.1 z.2 / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • (χ z.2 ^ 2 • C z.1 a k z.2)) +
          ∑ k ∈ Finset.range (N + 1),
            ((k : ℝ) * s ^ (k - 1)) • (χ z.2 ^ 2 • C z.1 a k z.2)) -
      (rawBundleConnLap g ((LeviCivita g).alternating m)
          (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1)
            (fun j y => χ y ^ 2 • C z.1 a j y) N s) z.2 -
        K z.2 (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1)
          (fun j y => χ y ^ 2 • C z.1 a j y) N s z.2)) =
      (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
        (rawBundleConnLap g ((LeviCivita g).alternating m)
            (fun y => χ y ^ 2 • C z.1 a N y) z.2 -
          K z.2 (χ z.2 ^ 2 • C z.1 a N z.2)))
    {z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M} (hzW : (z.1.1, z.2) ∈ W)
    (hzb : z.2 ∈ (formTriv (m := m) (E := E) c).baseSet) (he0 : 0 ≤ e z.1.1 z.2) :
    qCoord g K χ e C N c z =
      (-(((4 * Real.pi)⁻¹) ^ 2 *
          ∫ s in Ioc (0 : ℝ) 1, s ^ (N - 2) * gaussCut (e z.1.1 z.2 / s))) •
        (formTriv (m := m) (E := E) c
          ⟨z.2, formGen g K (fun y => χ y ^ 2 • C z.1.1 z.1.2 N y) z.2⟩).2 := by
  rw [qCoord]
  have hint : ∀ s ∈ Ioc (0 : ℝ) 1,
      (formTriv (m := m) (E := E) c ⟨z.2, resExt g K χ e C N s z.1.1 z.1.2 z.2⟩).2 =
        (-(((4 * Real.pi)⁻¹) ^ 2 * (s ^ (N - 2) * gaussCut (e z.1.1 z.2 / s)))) •
          (formTriv (m := m) (E := E) c
            ⟨z.2, formGen g K (fun y => χ y ^ 2 • C z.1.1 z.1.2 N y) z.2⟩).2 := by
    intro s hs
    rw [resExt_of_pos hn hs.1, hnear (z.1.1, z.2) hzW z.1.2 s hs.1,
      lastSource_coef_eq hn hN hs.1 he0]
    exact ((formTriv (m := m) (E := E) c).linear ℝ hzb).map_smul _ _
  rw [setIntegral_congr_fun measurableSet_Ioc hint, integral_smul_const, integral_neg,
    integral_const_mul]

variable {g K χ e C} in
/-- **The time-integrated residual is `C^{N-2}` in centre, input and point.** -/
theorem contMDiffOn_qCoord (hn : (Module.finrank ℝ E : ℝ) = 4) (hN : 2 ≤ N) (c : M)
    {V : Set M} (hV : IsOpen V)
    (he : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ))
    (he0 : ∀ p ∈ V, ∀ q, 0 ≤ e p q)
    (hβ : ∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    {W : Set (M × M)}
    (hnear : ∀ z ∈ W, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
      ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e z.1 z.2 / (2 * s))) •
        ((e z.1 z.2 / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • (χ z.2 ^ 2 • C z.1 a k z.2)) +
          ∑ k ∈ Finset.range (N + 1),
            ((k : ℝ) * s ^ (k - 1)) • (χ z.2 ^ 2 • C z.1 a k z.2)) -
      (rawBundleConnLap g ((LeviCivita g).alternating m)
          (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1)
            (fun j y => χ y ^ 2 • C z.1 a j y) N s) z.2 -
        K z.2 (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1)
          (fun j y => χ y ^ 2 • C z.1 a j y) N s z.2)) =
      (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
        (rawBundleConnLap g ((LeviCivita g).alternating m)
            (fun y => χ y ^ 2 • C z.1 a N y) z.2 -
          K z.2 (χ z.2 ^ 2 • C z.1 a N z.2)))
    {U₀ : Set M} (hU₀V : U₀ ⊆ V) {ρ : M × M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ ρ) (hρW : tsupport ρ ⊆ W)
    (hρgap : ∀ p ∈ U₀, ∀ q, (p, q) ∈ tsupport (fun z => 1 - ρ z) → 0 < e p q) :
    ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ) (N - 2 : ℕ) (qCoord g K χ e C N c)
      {z | z.1.1 ∈ U₀ ∧ z.2 ∈ (formTriv (m := m) (E := E) c).baseSet} := by
  let S : Set ((M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M) :=
    {z | z.1.1 ∈ U₀ ∧ z.2 ∈ (formTriv (m := m) (E := E) c).baseSet}
  have hπ : ContMDiff ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) :=
    contMDiff_fst.fst.prodMk contMDiff_snd
  have hρz : ContMDiff ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => ρ (z.1.1, z.2)) := hρ.comp hπ
  -- the last source in coordinates
  let FN : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M → E [⋀^Fin m]→L[ℝ] ℝ := fun z =>
    (formTriv (m := m) (E := E) c
      ⟨z.2, formGen g K (fun y => χ y ^ 2 • C z.1.1 z.1.2 N y) z.2⟩).2
  have hFN : ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ) ∞ FN
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ
        (formTriv (m := m) (E := E) c).baseSet) := by
    have hgen := contMDiffOn_formGen_param (g := g) (K := K)
      (IP := 𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))
      ((hV.prod isOpen_univ).prod isOpen_univ)
      (σ := fun w y => χ y ^ 2 • C w.1 w.2 N y) (hβ N)
    have hmaps : MapsTo (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M =>
        (⟨z.2, formGen g K (fun y => χ y ^ 2 • C z.1.1 z.1.2 N y) z.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
        ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ
          (formTriv (m := m) (E := E) c).baseSet) (formTriv (m := m) (E := E) c).source :=
      fun z hz => (formTriv (m := m) (E := E) c).mem_source.mpr hz.2
    exact ((Trivialization.contMDiffOn_iff hmaps).mp
      (hgen.mono (fun z hz => ⟨hz.1, mem_univ _⟩))).2
  -- the energy factor
  let gI : ℝ → ℝ := fun E₀ => ∫ s in Ioc (0 : ℝ) 1, s ^ (N - 2) * gaussCut (E₀ / s)
  have hgI : ContDiff ℝ (N - 2 : ℕ) gI := contDiff_gaussInt (N - 2)
  have hscal : ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ)
      (N - 2 : ℕ) (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M =>
        -(((4 * Real.pi)⁻¹) ^ 2 * gI (e z.1.1 z.2)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) := by
    have he' : ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ)
        (N - 2 : ℕ) (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => e z.1.1 z.2)
        ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
      (he.comp hπ.contMDiffOn (fun z hz => ⟨hz.1.1, mem_univ _⟩)).of_le
        (natCast_le_infty (N - 2))
    have h : ContDiff ℝ (N - 2 : ℕ) (fun E₀ : ℝ => -(((4 * Real.pi)⁻¹) ^ 2 * gI E₀)) :=
      (contDiff_const.mul hgI).neg
    exact fun z hz => h.comp_contMDiffWithinAt (he' z hz)
  let qNear : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M → E [⋀^Fin m]→L[ℝ] ℝ := fun z =>
    (-(((4 * Real.pi)⁻¹) ^ 2 * gI (e z.1.1 z.2))) • FN z
  have hqNear : ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ) (N - 2 : ℕ) qNear S :=
    (hscal.mono (fun z hz => ⟨⟨hU₀V hz.1, mem_univ _⟩, mem_univ _⟩)).smul
      ((hFN.mono (fun z hz => ⟨⟨hU₀V hz.1, mem_univ _⟩, hz.2⟩)).of_le
        (natCast_le_infty (N - 2)))
  have hsplit : ∀ z ∈ S, qCoord g K χ e C N c z =
      ρ (z.1.1, z.2) • qNear z + (1 - ρ (z.1.1, z.2)) • qCoord g K χ e C N c z := by
    intro z hz
    by_cases h0 : ρ (z.1.1, z.2) = 0
    · rw [h0, zero_smul, zero_add, sub_zero, one_smul]
    · have hzW : (z.1.1, z.2) ∈ W := hρW (subset_tsupport _ h0)
      have hq := qCoord_eq_near N hn hN c hnear hzW hz.2 (he0 _ (hU₀V hz.1) _)
      rw [show qNear z = qCoord g K χ e C N c z from hq.symm, ← add_smul, add_sub_cancel,
        one_smul]
  have h1 : ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ) (N - 2 : ℕ)
      (fun z => ρ (z.1.1, z.2) • qNear z) S :=
    (hρz.contMDiffOn.of_le (natCast_le_infty (N - 2))).smul hqNear
  have hfar := contMDiffOn_qCoord_far (g := g) (K := K) N c hV he hβ
  have hfarO := isOpen_farSet (m := m) (E := E) c hV he.continuousOn
  have h2 : ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
      𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ) (N - 2 : ℕ)
      (fun z => (1 - ρ (z.1.1, z.2)) • qCoord g K χ e C N c z) S := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    by_cases ht : (z.1.1, z.2) ∈ tsupport (fun w => 1 - ρ w)
    · have hpos := hρgap _ hz.1 _ ht
      have hq : ContMDiffAt ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
          𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ) ∞ (qCoord g K χ e C N c) z :=
        hfar.contMDiffAt (hfarO.mem_nhds ⟨hU₀V hz.1, hpos, hz.2⟩)
      exact ((contMDiff_const.sub hρz) z).of_le (natCast_le_infty (N - 2)) |>.smul
        (hq.of_le (natCast_le_infty (N - 2)))
    · have hev : (fun w : M × M => 1 - ρ w) =ᶠ[𝓝 (z.1.1, z.2)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp ht
      have hev' : (fun z' : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M =>
          (1 - ρ (z'.1.1, z'.2)) • qCoord g K χ e C N c z') =ᶠ[𝓝 z] fun _ => 0 := by
        have hc : ContinuousAt (fun z' : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z'.1.1, z'.2)) z :=
          hπ.continuous.continuousAt
        filter_upwards [hc.eventually hev] with z' hz'
        simp only [Pi.zero_apply] at hz'
        rw [hz', zero_smul]
      exact contMDiffAt_const.congr_of_eventuallyEq hev'
  exact (h1.add h2).congr hsplit

end Residual

section Glue

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]

/-- **A near/far partition function.** For a compact set `Kc` of centres, an energy `e` that is
continuous on `V × M` (`Kc ⊆ V`) and at least `c₀ > 0` off an open set `W`, there is a smooth
`ρ` on `M × M` with closed support in `W` such that `1 - ρ` lives where the energy is positive. -/
theorem exists_nearFar_cutoff {Kc V : Set M} (hKc : IsCompact Kc) (hKV : Kc ⊆ V)
    {e : M → M → ℝ} (he : ContinuousOn (Function.uncurry e) (V ×ˢ univ))
    {W : Set (M × M)} (hW : IsOpen W) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ p ∈ Kc, ∀ q, (p, q) ∉ W → c₀ ≤ e p q) :
    ∃ ρ : M × M → ℝ, ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ ρ ∧ tsupport ρ ⊆ W ∧
      ∀ p ∈ Kc, ∀ q, (p, q) ∈ tsupport (fun z => 1 - ρ z) → 0 < e p q := by
  let A : Set (M × M) := (Kc ×ˢ univ) ∩ Function.uncurry e ⁻¹' Iic (c₀ / 2)
  have hA : IsClosed A := (he.mono (prod_mono hKV subset_rfl)).preimage_isClosed_of_isClosed
    (hKc.isClosed.prod isClosed_univ) isClosed_Iic
  have hAW : Disjoint Wᶜ A := by
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro z ⟨hzW, hzA⟩
    have h1 := hgap z.1 hzA.1.1 z.2 hzW
    have h2 : e z.1 z.2 ≤ c₀ / 2 := hzA.2
    linarith
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) hW.isClosed_compl hA hAW
  refine ⟨f, f.contMDiff, ?_, ?_⟩
  · intro z hz
    by_contra hzW
    have hev : ∀ᶠ y in 𝓝 z, f y = 0 :=
      (eventually_nhdsSet_iff_forall.mp hf0) z hzW
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz
  · intro p hp q hq
    by_contra hneg
    have hzA : (p, q) ∈ A := ⟨⟨hp, mem_univ _⟩, show e p q ≤ c₀ / 2 by linarith [not_lt.mp hneg]⟩
    have hev : ∀ᶠ y in 𝓝 (p, q), f y = 1 := (eventually_nhdsSet_iff_forall.mp hf1) _ hzA
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
    filter_upwards [hev] with y hy
    simp [hy]

end Glue


end EllReg

end IndexTheory
