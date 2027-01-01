import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.Components

/-! # Hölder modulus of the covariant and contravariant Ricci components -/
noncomputable section
open Set Metric Manifold
open scoped Topology Manifold ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Tensor.Coordinates

variable {n : ℕ} {r : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {m L : ℝ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

theorem IsEllipticChart.abs_tensor_modelBasis_le (h : IsEllipticChart g m L o r φ)
    (z : coordinateBall n r) {s : ℕ} (T : Tensor0SSpace s (𝓡 n) z) (v : Fin s → Idx)
    {B : ℝ} (hT : Real.sqrt (normSq0S h.chart.coordinateMetric z s T) ≤ B) :
    |T (fun i => modelBasis n (v i))| ≤ B * (L * modelBasisBound n) ^ s := by
  have hh := abs_apply_le_norm0S h.chart.coordinateMetric z s T (fun i => modelBasis n (v i))
  apply hh.trans
  apply mul_le_mul hT _ (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans hT)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => Real.sqrt_nonneg _)
      (fun i _ => h.chart.basis_length_le h.ellipticity z (v i))

theorem IsEllipticChart.abs_ricciComponent_le (h : IsEllipticChart g m L o r φ)
    (z : coordinateBall n r) {N : ℝ}
    (hR : Real.sqrt (normSq0S g (φ z) 2 (metricRicciAt g (φ z))) ≤ N) (v : Fin 2 → Idx) :
    |h.chart.ricciComponent v z| ≤ N * (L * modelBasisBound n) ^ 2 := by
  rw [IsChart.ricciComponent, h.chart.parameterRicci_eq]
  apply (h.chart.abs_ricci_param_le z hR _ _).trans
  rw [sq]
  apply mul_le_mul_of_nonneg_left _ ((Real.sqrt_nonneg _).trans hR)
  exact mul_le_mul (h.chart.basis_length_le h.ellipticity z _)
    (h.chart.basis_length_le h.ellipticity z _) (Real.sqrt_nonneg _)
    (mul_nonneg h.ellipticity.upper_nonneg (modelBasisBound_pos n).le)

section Family
variable {M : ℕ → Type*} [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)} {N D : ℝ}

theorem uniformHolderBound_ricciComponent (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s))
    (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 2 (metricRicciAt (g s) (φ s z))) ≤ N)
    (hD : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 3 (metricNablaRic (g s) (φ s z))) ≤ D)
    {α : ℝ≥0} (ha : α ≤ 1) {K : Set E} (hK : Bornology.IsBounded K) (hKU : K ⊆ U)
    (v : Fin 2 → Idx) :
    UniformHolderBound α (fun s (x : K) => (h s).chart.ricciComponent v x) := by
  classical
  have hΓ (a i j) : BoundedScalarFamilyOn U (fun s => (h s).chart.parameterConnection a i j) := by
    apply boundedScalarFamilyOn_of_le (C := coordinateConnectionBound n m / r)
    intro s x hx
    let z : coordinateBall n r := ⟨x, hx⟩
    rw [← (h s).chart.chartChristoffel_eqOn z a i j hx]
    exact (h s).chart.christoffel_bound (h s).ellipticity z a i j
  have hB (w : Fin 2 → Idx) : BoundedScalarFamilyOn U (fun s => (h s).chart.ricciComponent w) :=
    boundedScalarFamilyOn_of_le fun s x hx => (h s).abs_ricciComponent_le ⟨x, hx⟩ (hR s _) w
  have hPartial (a : Idx) :
      BoundedScalarFamilyOn U (fun s => partialDeriv a ((h s).chart.ricciComponent v)) := by
    let w : Fin 3 → Idx := Fin.cons a v
    let f (s : ℕ) (x : E) := if hx : x ∈ U then
      metricNablaRic (h s).chart.coordinateMetric (⟨x, hx⟩ : coordinateBall n r)
        (fun j => modelBasis n (w j)) else 0
    have hN : BoundedScalarFamilyOn U f := by
      apply boundedScalarFamilyOn_of_le (C := D * (L * modelBasisBound n) ^ 3)
      intro s x hx
      simp only [f, dite_eq_left hx]
      apply (h s).abs_tensor_modelBasis_le _ _ w
      rw [(h s).chart.normSq_nablaRic_param]
      exact hD s _
    apply (hN.add (boundedScalarFamilyOn_sum fun b => boundedScalarFamilyOn_sum fun j =>
      (hΓ a (v b) j).mul (hB (Function.update v b j)))).congr
    intro s x hx
    rw [(h s).chart.partial_ricciComponent (⟨x, hx⟩ : coordinateBall n r)]
    simp only [f, dite_eq_left hx]
    congr 3
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  obtain ⟨C, hC⟩ := exists_norm_fderiv_bound_of_partials hPartial
  have hlip s : LipschitzOnWith C ((h s).chart.ricciComponent v) U :=
    (convex_ball 0 r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => (((h s).chart.contDiffOn_ricciComponent v).contDiffAt
        (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)) (fun x hx => hC s x hx)
  obtain ⟨B, hB⟩ := hB v
  exact uniformHolderBound_of_lipschitzOn hK ha (fun s => (hlip s).mono hKU)
    (fun s x hx => (hB s x (hKU hx)).trans_eq rfl)
end Family

end DifferentialGeometry.HarmonicRadius
