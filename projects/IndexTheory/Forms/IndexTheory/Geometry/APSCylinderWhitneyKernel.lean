import IndexTheory.Geometry.APSCylinderUniformBounds
import IndexTheory.Geometry.WhitneyFormSection
import IndexTheory.Analysis.APSHalfLineDerivativeBounds
import IndexTheory.Geometry.CollarProductStar

/-!
# APS cylinder kernels in Whitney coordinates

The half-line APS heat kernels of the boundary operator, assembled over the eigenforms of the
boundary three-manifold into matrix kernels on the even fibre Λ⁰ × Λ² and (through the
product star) the odd fibre Λ¹ × Λ³ of the Whitney embedding: uniform bounds
`K (1/t)^N` times a Gaussian for `0 < t ≤ 1`, continuity on `u, v ≥ 0`, and the `u`-derivative.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

open Set Filter Function
open scoped Topology

/-! ### Odd forms in Whitney coordinates (APS step A2.4(b))

The odd half `Ω¹ ⊕ Ω³` of the forms on a three-manifold, in Whitney coordinates: the same rank-one
pair kernels and mode-kernel series as for the even half (`WhitneyFormSection`), in degrees 1 and 3.
The odd part of the APS cylinder kernel is the mode series over the star-transported eigenforms
`S φ_i` (`S = Collar.evenOddStar`). -/

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M)

/-! #### Pairs of a one-form and a three-form (the odd forms `Ω¹ ⊕ Ω³` of a three-manifold) -/

/-- The Whitney model fibre of even forms on a three-manifold: `Λ¹ V* × Λ³ V*`. -/
def OddFibre (n : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)

instance (n : ℕ) : NormedAddCommGroup (OddFibre n) :=
  inferInstanceAs (NormedAddCommGroup
    ((EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)))

instance (n : ℕ) : NormedSpace ℝ (OddFibre n) :=
  inferInstanceAs (NormedSpace ℝ
    ((EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)))

instance (n : ℕ) : CompleteSpace (OddFibre n) :=
  inferInstanceAs (CompleteSpace
    ((EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)))

/-- First projection `OddFibre n → Λ¹ V*`. -/
def OddFibre.fst (n : ℕ) : OddFibre n →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) :=
  ContinuousLinearMap.fst ℝ _ _

/-- Second projection `OddFibre n → Λ³ V*`. -/
def OddFibre.snd (n : ℕ) : OddFibre n →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) :=
  ContinuousLinearMap.snd ℝ _ _

theorem OddFibre.norm_fst_le (n : ℕ) : ‖OddFibre.fst n‖ ≤ 1 :=
  ContinuousLinearMap.norm_fst_le _ _ _

theorem OddFibre.norm_snd_le (n : ℕ) : ‖OddFibre.snd n‖ ≤ 1 :=
  ContinuousLinearMap.norm_snd_le _ _ _

/-- Building an element of `OddFibre n`. -/
def OddFibre.mk {n : ℕ} (a : EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) : OddFibre n := (a, b)

theorem OddFibre.norm_mk_le {n : ℕ} {a : EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {b : EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖OddFibre.mk a b‖ ≤ r :=
  norm_prod_le_iff.mpr ⟨ha, hb⟩

theorem OddFibre.continuous_mk {n : ℕ} {X : Type*} [TopologicalSpace X]
    {a : X → EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ}
    {b : X → EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => OddFibre.mk (a x) (b x) :=
  ha.prodMk hb

/-- Whitney coordinates of a pair `(β, γ) ∈ Ω¹ × Ω³`. -/
def oddPairVec (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y : M) :
    OddFibre W.n :=
  OddFibre.mk (W.formVec 1 φ.1 y) (W.formVec 3 φ.2 y)

/-- The metric covector of a pair `(f, ω)`. -/
def oddPairCovec (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y : M) :
    OddFibre W.n →L[ℝ] ℝ :=
  (W.formCovec g 1 φ.1 y).comp (OddFibre.fst W.n) + (W.formCovec g 3 φ.2 y).comp (OddFibre.snd W.n)

/-- The rank-one matrix kernel of a pair: `β ↦ ⟨φ(y'), ρ_{y'} β⟩_g · ι_y φ(y)`. -/
def oddPairKernel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y y' : M) :
    OddFibre W.n →L[ℝ] OddFibre W.n :=
  (W.oddPairCovec g φ y').smulRight (W.oddPairVec φ y)

omit [FiniteDimensional ℝ E] in
theorem continuous_oddPairVec (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) :
    Continuous (W.oddPairVec φ) :=
  OddFibre.continuous_mk (W.continuous_formVec 1 φ.1) (W.continuous_formVec 3 φ.2)

theorem continuous_oddPairCovec (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) :
    Continuous (W.oddPairCovec g φ) :=
  ((W.continuous_formCovec g 1 φ.1).clm_comp continuous_const).add
    ((W.continuous_formCovec g 3 φ.2).clm_comp continuous_const)

theorem continuous_oddPairKernel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) :
    Continuous fun p : M × M => W.oddPairKernel g φ p.1 p.2 :=
  (ContinuousLinearMap.smulRightL ℝ (OddFibre W.n) (OddFibre W.n)).continuous₂.comp
    (((W.continuous_oddPairCovec g φ).comp continuous_snd).prodMk
      ((W.continuous_oddPairVec φ).comp continuous_fst))

theorem norm_oddPairKernel (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y y' : M) :
    ‖W.oddPairKernel g φ y y'‖ = ‖W.oddPairCovec g φ y'‖ * ‖W.oddPairVec φ y‖ :=
  ContinuousLinearMap.norm_smulRight_apply _ _

private theorem c15_sqrt_le_left {a b : ℝ} (hb : 0 ≤ b) : √a ≤ √(a + b) :=
  Real.sqrt_le_sqrt (by linarith)

private theorem c15_sqrt_le_right {a b : ℝ} (ha : 0 ≤ a) : √b ≤ √(a + b) :=
  Real.sqrt_le_sqrt (by linarith)

theorem exists_norm_oddPairVec_le [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3)
      (y : M), ‖W.oddPairVec φ y‖ ≤ C * √(metricExteriorInnerAt g y (φ.1 y) (φ.1 y) +
        metricExteriorInnerAt g y (φ.2 y) (φ.2 y)) := by
  obtain ⟨A₀, hA₀, hv₀⟩ := W.exists_norm_formVec_le g 1
  obtain ⟨A₂, hA₂, hv₂⟩ := W.exists_norm_formVec_le g 3
  refine ⟨A₀ + A₂, by positivity, fun φ y => OddFibre.norm_mk_le ?_ ?_⟩
  · refine (hv₀ φ.1 y).trans ?_
    have h := c15_sqrt_le_left (a := metricExteriorInnerAt g y (φ.1 y) (φ.1 y))
      (metricExteriorInnerAt_self_nonneg g y (φ.2 y))
    have h0 := Real.sqrt_nonneg (metricExteriorInnerAt g y (φ.1 y) (φ.1 y))
    nlinarith
  · refine (hv₂ φ.2 y).trans ?_
    have h := c15_sqrt_le_right (b := metricExteriorInnerAt g y (φ.2 y) (φ.2 y))
      (metricExteriorInnerAt_self_nonneg g y (φ.1 y))
    have h0 := Real.sqrt_nonneg (metricExteriorInnerAt g y (φ.2 y) (φ.2 y))
    nlinarith

theorem exists_norm_oddPairCovec_le [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3)
      (y : M), ‖W.oddPairCovec g φ y‖ ≤ C * √(metricExteriorInnerAt g y (φ.1 y) (φ.1 y) +
        metricExteriorInnerAt g y (φ.2 y) (φ.2 y)) := by
  obtain ⟨B₀, hB₀, hc₀⟩ := W.exists_norm_formCovec_le g 1
  obtain ⟨B₂, hB₂, hc₂⟩ := W.exists_norm_formCovec_le g 3
  refine ⟨B₀ + B₂, by positivity, fun φ y => (norm_add_le _ _).trans ?_⟩
  have h1 : ‖(W.formCovec g 1 φ.1 y).comp (OddFibre.fst W.n)‖ ≤
      B₀ * √(metricExteriorInnerAt g y (φ.1 y) (φ.1 y) +
        metricExteriorInnerAt g y (φ.2 y) (φ.2 y)) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (OddFibre.norm_fst_le W.n)).trans
        ((hc₀ φ.1 y).trans ?_))
    exact mul_le_mul_of_nonneg_left (c15_sqrt_le_left
      (metricExteriorInnerAt_self_nonneg g y (φ.2 y))) hB₀
  have h2 : ‖(W.formCovec g 3 φ.2 y).comp (OddFibre.snd W.n)‖ ≤
      B₂ * √(metricExteriorInnerAt g y (φ.1 y) (φ.1 y) +
        metricExteriorInnerAt g y (φ.2 y) (φ.2 y)) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (OddFibre.norm_snd_le W.n)).trans
        ((hc₂ φ.2 y).trans ?_))
    exact mul_le_mul_of_nonneg_left (c15_sqrt_le_right
      (metricExteriorInnerAt_self_nonneg g y (φ.1 y))) hB₂
  have := add_le_add h1 h2
  rw [← add_mul] at this
  exact this

/-- **Uniform bound for pair kernels**: `‖oddPairKernel φ y y'‖ ≤ C |φ(y)| |φ(y')|`, where
`|φ(y)|² = |f(y)|² + |ω(y)|²`. -/
theorem exists_norm_oddPairKernel_le [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3)
      (y y' : M), ‖W.oddPairKernel g φ y y'‖ ≤
        C * (√(metricExteriorInnerAt g y (φ.1 y) (φ.1 y) +
            metricExteriorInnerAt g y (φ.2 y) (φ.2 y)) *
          √(metricExteriorInnerAt g y' (φ.1 y') (φ.1 y') +
            metricExteriorInnerAt g y' (φ.2 y') (φ.2 y'))) := by
  obtain ⟨A, hA, hv⟩ := W.exists_norm_oddPairVec_le g
  obtain ⟨B, hB, hc⟩ := W.exists_norm_oddPairCovec_le g
  refine ⟨B * A, by positivity, fun φ y y' => ?_⟩
  rw [norm_oddPairKernel]
  refine (mul_le_mul (hc φ y') (hv φ y) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Data
end Whitney

/-! ### Mode-kernel series in Whitney coordinates (APS step A2.4)

For a family of pairs `φ_i = (f_i, ω_i) ∈ Ω⁰ × Ω²` on a compact manifold with a Whitney embedding
and scalar mode kernels `k_i(u, v)`, the series
`S((u,y),(v,y')) = Σ_i k_i(u,v) · oddPairKernel φ_i y y'  : Λ¹V* × Λ³V* → Λ¹V* × Λ³V*`
is bounded and continuous on `u, v ≥ 0` as soon as
`|k_i(u,v)| √(|φ_i(y)|² |φ_i(y')|²) ≤ m_i G(u,v)` with `Σ m_i < ∞` (Weierstrass M-test).
This is the form in which the APS cylinder kernels (and their `u`-derivatives) enter the gluing. -/

/-- The pointwise density `|f(y)|² + |ω(y)|²` of a pair `(β, γ) ∈ Ω¹ × Ω³`. -/
def oddPairDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y : M) : ℝ :=
  metricExteriorInnerAt g y (φ.1 y) (φ.1 y) + metricExteriorInnerAt g y (φ.2 y) (φ.2 y)

theorem oddPairDensity_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y : M) :
    0 ≤ oddPairDensity g φ y :=
  add_nonneg (metricExteriorInnerAt_self_nonneg g y _) (metricExteriorInnerAt_self_nonneg g y _)

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ι : Type*}

/-- One term `k_i(u,v) · oddPairKernel φ_i y y'` of a mode-kernel series (the scalar is put on the
vector side of the rank-one map). -/
def oddModeKernelTerm (k : ℝ) (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3)
    (y y' : M) : OddFibre W.n →L[ℝ] OddFibre W.n :=
  (W.oddPairCovec g φ y').smulRight (k • W.oddPairVec φ y)

theorem norm_oddModeKernelTerm (k : ℝ)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y y' : M) :
    ‖W.oddModeKernelTerm g k φ y y'‖ = |k| * ‖W.oddPairKernel g φ y y'‖ := by
  rw [oddModeKernelTerm, norm_oddPairKernel, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
    Real.norm_eq_abs]
  ring

/-- The mode-kernel series `Σ_i k_i(u,v) · oddPairKernel φ_i y y'`. -/
def oddModeKernelSeries (k : ι → ℝ → ℝ → ℝ)
    (φ : ι → DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (p q : ℝ × M) :
    OddFibre W.n →L[ℝ] OddFibre W.n :=
  ∑' i, W.oddModeKernelTerm g (k i p.1 q.1) (φ i) p.2 q.2

/-- Each term is bounded by `C m_i G(u,v)`. -/
theorem norm_oddModeKernel_term_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ y y', ‖W.oddPairKernel g φ y y'‖ ≤
      C * (√(oddPairDensity g φ y) * √(oddPairDensity g φ y')))
    {k : ι → ℝ → ℝ → ℝ}
    {φ : ι → DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3}
    {m : ι → ℝ} {G : ℝ → ℝ → ℝ}
    (hdom : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k i u v| * √(oddPairDensity g (φ i) y * oddPairDensity g (φ i) y') ≤ m i * G u v)
    (i : ι) {p q : ℝ × M} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    ‖W.oddModeKernelTerm g (k i p.1 q.1) (φ i) p.2 q.2‖ ≤ C * (m i * G p.1 q.1) := by
  rw [norm_oddModeKernelTerm]
  have hk := hC (φ i) p.2 q.2
  rw [← Real.sqrt_mul (oddPairDensity_nonneg g (φ i) p.2)] at hk
  calc |k i p.1 q.1| * ‖W.oddPairKernel g (φ i) p.2 q.2‖
      ≤ |k i p.1 q.1| * (C * √(oddPairDensity g (φ i) p.2 * oddPairDensity g (φ i) q.2)) :=
        mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = C * (|k i p.1 q.1| * √(oddPairDensity g (φ i) p.2 * oddPairDensity g (φ i) q.2)) := by ring
    _ ≤ C * (m i * G p.1 q.1) := mul_le_mul_of_nonneg_left (hdom i p.1 q.1 p.2 q.2 hp hq) hC0

/-- **Bound for mode-kernel series**: `‖S(p, q)‖ ≤ C (Σ_i m_i) G(u,v)` for `u, v ≥ 0`. -/
theorem norm_oddModeKernelSeries_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ y y', ‖W.oddPairKernel g φ y y'‖ ≤
      C * (√(oddPairDensity g φ y) * √(oddPairDensity g φ y')))
    {k : ι → ℝ → ℝ → ℝ}
    {φ : ι → DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3}
    {m : ι → ℝ} {G : ℝ → ℝ → ℝ} (hms : Summable m)
    (hdom : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k i u v| * √(oddPairDensity g (φ i) y * oddPairDensity g (φ i) y') ≤ m i * G u v)
    {p q : ℝ × M} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    ‖W.oddModeKernelSeries g k φ p q‖ ≤ C * ((∑' i, m i) * G p.1 q.1) := by
  have hsum : HasSum (fun i => C * (m i * G p.1 q.1)) (C * ((∑' i, m i) * G p.1 q.1)) :=
    (hms.hasSum.mul_right (G p.1 q.1)).mul_left C
  exact tsum_of_norm_bounded hsum fun i => W.norm_oddModeKernel_term_le g hC0 hC hdom i hp hq

/-- **Continuity of mode-kernel series** on `{u ≥ 0} × {v ≥ 0}` (Weierstrass M-test). -/
theorem continuousOn_oddModeKernelSeries {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ y y', ‖W.oddPairKernel g φ y y'‖ ≤
      C * (√(oddPairDensity g φ y) * √(oddPairDensity g φ y')))
    {k : ι → ℝ → ℝ → ℝ}
    {φ : ι → DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3}
    {m : ι → ℝ} {G : ℝ → ℝ → ℝ} (hms : Summable m) (hm0 : ∀ i, 0 ≤ m i)
    (hG : ∀ u v, 0 ≤ u → 0 ≤ v → G u v ≤ 1)
    (hk : ∀ i, Continuous fun p : ℝ × ℝ => k i p.1 p.2)
    (hdom : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k i u v| * √(oddPairDensity g (φ i) y * oddPairDensity g (φ i) y') ≤ m i * G u v) :
    ContinuousOn (fun pq : (ℝ × M) × (ℝ × M) => W.oddModeKernelSeries g k φ pq.1 pq.2)
      {pq | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} := by
  have hcont : ∀ i, Continuous fun pq : (ℝ × M) × (ℝ × M) =>
      W.oddModeKernelTerm g (k i pq.1.1 pq.2.1) (φ i) pq.1.2 pq.2.2 := fun i =>
    (ContinuousLinearMap.smulRightL ℝ (OddFibre W.n) (OddFibre W.n)).continuous₂.comp
      (((W.continuous_oddPairCovec g (φ i)).comp (continuous_snd.comp continuous_snd)).prodMk
        (((hk i).comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd))).smul
          ((W.continuous_oddPairVec (φ i)).comp (continuous_snd.comp continuous_fst))))
  refine continuousOn_tsum (u := fun i => C * m i) (fun i => (hcont i).continuousOn)
    (hms.mul_left C) fun i pq hpq => ?_
  refine (W.norm_oddModeKernel_term_le g hC0 hC hdom i hpq.1 hpq.2).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hm0 i) (hG _ _ hpq.1 hpq.2)) hC0

theorem oddModeKernelTerm_eq_smulRightL (k : ℝ)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y y' : M) :
    W.oddModeKernelTerm g k φ y y' =
      ContinuousLinearMap.smulRightL ℝ (OddFibre W.n) (OddFibre W.n) (W.oddPairCovec g φ y')
        (k • W.oddPairVec φ y) := rfl

theorem hasDerivAt_oddModeKernelTerm {f : ℝ → ℝ} {f' u : ℝ} (hf : HasDerivAt f f' u)
    (φ : DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3) (y y' : M) :
    HasDerivAt (fun z => W.oddModeKernelTerm g (f z) φ y y') (W.oddModeKernelTerm g f' φ y y') u := by
  have h := (ContinuousLinearMap.smulRightL ℝ (OddFibre W.n) (OddFibre W.n)
    (W.oddPairCovec g φ y')).hasFDerivAt.comp_hasDerivAt u (hf.smul_const (W.oddPairVec φ y))
  simp only [Function.comp_def] at h
  simp only [oddModeKernelTerm_eq_smulRightL]
  exact h

/-- **Termwise `u`-differentiation of mode-kernel series** at interior points `u > 0`: if
`∂_u k_i = k'_i` and both families are dominated as above, then
`∂_u S_k((u,y),(v,y')) = S_{k'}((u,y),(v,y'))`. -/
theorem hasDerivAt_oddModeKernelSeries {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ φ y y', ‖W.oddPairKernel g φ y y'‖ ≤
      C * (√(oddPairDensity g φ y) * √(oddPairDensity g φ y')))
    {k k' : ι → ℝ → ℝ → ℝ}
    {φ : ι → DifferentialForm 𝓘(ℝ, E) M 1 × DifferentialForm 𝓘(ℝ, E) M 3}
    {m m' : ι → ℝ} {G G' : ℝ → ℝ → ℝ} (hms : Summable m) (hms' : Summable m')
    (hm0' : ∀ i, 0 ≤ m' i) (hG' : ∀ u v, 0 ≤ u → 0 ≤ v → G' u v ≤ 1)
    (hdom : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k i u v| * √(oddPairDensity g (φ i) y * oddPairDensity g (φ i) y') ≤ m i * G u v)
    (hdom' : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k' i u v| * √(oddPairDensity g (φ i) y * oddPairDensity g (φ i) y') ≤ m' i * G' u v)
    (hderiv : ∀ i u v, 0 < u → HasDerivAt (fun w => k i w v) (k' i u v) u)
    {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (y y' : M) :
    HasDerivAt (fun w => W.oddModeKernelSeries g k φ (w, y) (v, y'))
      (W.oddModeKernelSeries g k' φ (u, y) (v, y')) u := by
  have hsum0 : Summable fun i => W.oddModeKernelTerm g (k i u v) (φ i) y y' :=
    Summable.of_norm_bounded ((hms.mul_right (G u v)).mul_left C) fun i =>
      W.norm_oddModeKernel_term_le g hC0 hC hdom i (p := (u, y)) (q := (v, y')) hu.le hv
  have h := hasDerivAt_tsum_of_isPreconnected (u := fun i => C * m' i) (t := Set.Ioi (0 : ℝ))
    (g := fun i z => W.oddModeKernelTerm g (k i z v) (φ i) y y')
    (g' := fun i z => W.oddModeKernelTerm g (k' i z v) (φ i) y y')
    (hms'.mul_left C) isOpen_Ioi isPreconnected_Ioi
    (fun i w hw => W.hasDerivAt_oddModeKernelTerm g (hderiv i w v hw) (φ i) y y')
    (fun i w hw => (W.norm_oddModeKernel_term_le g hC0 hC hdom' i (p := (w, y)) (q := (v, y'))
      (le_of_lt hw) hv).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (hm0' i) (hG' _ _ (le_of_lt hw) hv)) hC0))
    hu hsum0 hu
  exact h

end Data
end Whitney

/-! ### The APS cylinder kernels in Whitney coordinates (APS step A2.4)

On the half-cylinder `[0, ∞) × Y` over a closed oriented Riemannian three-manifold `Y` with a
Whitney embedding `W`, the even-part APS heat kernels of `D*D` and `DD*` are the mode-kernel
series `K_t((u,y),(v,y')) = Σ_i k_{λ_i}(t,u,v) · pairKernel φ_i y y'` (values in
`End(Λ⁰V* × Λ²V*)`), with `φ_i = (f_i, ω_i)` the eigenforms of `B`. For `0 < t ≤ 1`:
* `‖K_t‖ ≤ K (1/t)^N e^{-(u-v)²/4t}` and `‖∂_u K_t‖ ≤ K (1/t)^N e^{-(u-v)²/8t}` on `u, v ≥ 0`,
  with `K, N` independent of `t`;
* `K_t` and `∂_u K_t` are continuous on `{u ≥ 0} × {v ≥ 0}`;
* `∂_u K_t = K^{(u)}_t` (termwise) for `u > 0`. -/

namespace SpectralEta

theorem continuous_dirichletHeatKernel (lam t : ℝ) :
    Continuous fun p : ℝ × ℝ => dirichletHeatKernel lam t p.1 p.2 := by
  unfold dirichletHeatKernel freeHeatKernel
  fun_prop

theorem continuous_robinHeatKernel (lam t : ℝ) :
    Continuous fun p : ℝ × ℝ => robinHeatKernel lam t p.1 p.2 := by
  unfold robinHeatKernel freeHeatKernel
  exact (continuous_const.mul (by fun_prop)).sub
    ((continuous_const.mul (by fun_prop)).mul (continuous_erfc.comp (by fun_prop)))

theorem continuous_apsHeatKernel (lam t : ℝ) :
    Continuous fun p : ℝ × ℝ => apsHeatKernel lam t p.1 p.2 := by
  unfold apsHeatKernel
  split_ifs
  · exact continuous_dirichletHeatKernel lam t
  · exact continuous_robinHeatKernel lam t

theorem continuous_apsHeatKernelAdj (lam t : ℝ) :
    Continuous fun p : ℝ × ℝ => apsHeatKernelAdj lam t p.1 p.2 := by
  unfold apsHeatKernelAdj
  split_ifs
  · exact continuous_robinHeatKernel lam t
  · exact continuous_dirichletHeatKernel lam t

theorem continuous_dirichletHeatKernelDu (lam t : ℝ) :
    Continuous fun p : ℝ × ℝ => dirichletHeatKernelDu lam t p.1 p.2 := by
  unfold dirichletHeatKernelDu freeHeatKernel
  fun_prop

theorem continuous_robinHeatKernelDu (lam t : ℝ) :
    Continuous fun p : ℝ × ℝ => robinHeatKernelDu lam t p.1 p.2 := by
  unfold robinHeatKernelDu freeHeatKernel
  exact (continuous_const.mul (by fun_prop)).sub
    (((continuous_const.mul (by fun_prop)).mul (continuous_erfc.comp (by fun_prop))).add
      (by fun_prop))

theorem continuous_apsHeatKernelDu (lam t : ℝ) :
    Continuous fun p : ℝ × ℝ => apsHeatKernelDu lam t p.1 p.2 := by
  unfold apsHeatKernelDu
  split_ifs
  · exact continuous_dirichletHeatKernelDu lam t
  · exact continuous_robinHeatKernelDu lam t

theorem continuous_apsHeatKernelAdjDu (lam t : ℝ) :
    Continuous fun p : ℝ × ℝ => apsHeatKernelAdjDu lam t p.1 p.2 := by
  unfold apsHeatKernelAdjDu
  split_ifs
  · exact continuous_robinHeatKernelDu lam t
  · exact continuous_dirichletHeatKernelDu lam t

end SpectralEta

section CylinderWhitneyKernel
open SpectralEta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]
  (W : Whitney.Data E M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (o : ManifoldOrientation 𝓘(ℝ, E) M 3)

/-- **The APS cylinder kernel of `D*D`** (even part) in Whitney coordinates. -/
def apsCylinderKernel (t : ℝ) : ℝ × M → ℝ × M →
    Whitney.Data.EvenFibre W.n →L[ℝ] Whitney.Data.EvenFibre W.n :=
  W.modeKernelSeries g (fun i => apsHeatKernel (evenSigEigenvalue g o i) t) (evenSigForm g o)

/-- **The APS cylinder kernel of `DD*`** (even part) in Whitney coordinates. -/
def apsCylinderKernelAdj (t : ℝ) : ℝ × M → ℝ × M →
    Whitney.Data.EvenFibre W.n →L[ℝ] Whitney.Data.EvenFibre W.n :=
  W.modeKernelSeries g (fun i => apsHeatKernelAdj (evenSigEigenvalue g o i) t) (evenSigForm g o)

/-- `∂_u` of the `D*D` cylinder kernel (as a mode series). -/
def apsCylinderKernelDu (t : ℝ) : ℝ × M → ℝ × M →
    Whitney.Data.EvenFibre W.n →L[ℝ] Whitney.Data.EvenFibre W.n :=
  W.modeKernelSeries g (fun i => apsHeatKernelDu (evenSigEigenvalue g o i) t) (evenSigForm g o)

/-- `∂_u` of the `DD*` cylinder kernel (as a mode series). -/
def apsCylinderKernelAdjDu (t : ℝ) : ℝ × M → ℝ × M →
    Whitney.Data.EvenFibre W.n →L[ℝ] Whitney.Data.EvenFibre W.n :=
  W.modeKernelSeries g (fun i => apsHeatKernelAdjDu (evenSigEigenvalue g o i) t)
    (evenSigForm g o)

private theorem c13_gauss_le_one {t : ℝ} (ht : 0 < t) (c : ℝ) (hc : 0 < c) (u v : ℝ) :
    Real.exp (-(u - v) ^ 2 / (c * t)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (u - v)])
    (by positivity))

/-- **Uniform Gaussian bounds for the cylinder kernels and their `u`-derivatives.** -/
theorem exists_norm_apsCylinderKernel_le :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p q : ℝ × M, 0 ≤ p.1 → 0 ≤ q.1 →
      ‖apsCylinderKernel W g o t p q‖ ≤ K * (1 / t) ^ N * Real.exp (-(p.1 - q.1) ^ 2 / (4 * t)) ∧
      ‖apsCylinderKernelAdj W g o t p q‖ ≤
        K * (1 / t) ^ N * Real.exp (-(p.1 - q.1) ^ 2 / (4 * t)) ∧
      ‖apsCylinderKernelDu W g o t p q‖ ≤
        K * (1 / t) ^ N * Real.exp (-(p.1 - q.1) ^ 2 / (8 * t)) ∧
      ‖apsCylinderKernelAdjDu W g o t p q‖ ≤
        K * (1 / t) ^ N * Real.exp (-(p.1 - q.1) ^ 2 / (8 * t)) := by
  obtain ⟨C, hC0, hC⟩ := W.exists_norm_pairKernel_le g
  obtain ⟨K₁, N₁, hK₁, hb₁⟩ := exists_apsCylinder_offDiag_uniform_bound g o
  obtain ⟨K₂, N₂, hK₂, hb₂⟩ := exists_apsCylinderDu_offDiag_uniform_bound g o
  refine ⟨C * (K₁ + K₂), N₁ + N₂, by positivity, fun t ht ht1 p q hp hq => ?_⟩
  obtain ⟨m₁, hm₁, hs₁, -, hd₁⟩ := hb₁ t ht ht1
  obtain ⟨m₂, hm₂, hs₂, -, hd₂⟩ := hb₂ t ht ht1
  have h1t : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hpow₁ : (1 / t) ^ N₁ ≤ (1 / t) ^ (N₁ + N₂) := pow_le_pow_right₀ h1t (by omega)
  have hpow₂ : (1 / t) ^ N₂ ≤ (1 / t) ^ (N₁ + N₂) := pow_le_pow_right₀ h1t (by omega)
  have hG4 := (Real.exp_pos (-(p.1 - q.1) ^ 2 / (4 * t))).le
  have hG8 := (Real.exp_pos (-(p.1 - q.1) ^ 2 / (8 * t))).le
  have hfin₁ : ∀ S : ℝ, S ≤ K₁ * (1 / t) ^ N₁ → ∀ G : ℝ, 0 ≤ G →
      C * (S * G) ≤ C * (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) * G := fun S hS G hG => by
    have hx : (0 : ℝ) ≤ (1 / t) ^ (N₁ + N₂) := by positivity
    have hK : K₁ ≤ K₁ + K₂ := by linarith
    have h2 : K₁ * (1 / t) ^ N₁ ≤ (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) :=
      mul_le_mul hK hpow₁ (by positivity) (by linarith)
    have h3 : S * G ≤ ((K₁ + K₂) * (1 / t) ^ (N₁ + N₂)) * G :=
      mul_le_mul_of_nonneg_right (hS.trans h2) hG
    calc C * (S * G) ≤ C * (((K₁ + K₂) * (1 / t) ^ (N₁ + N₂)) * G) :=
          mul_le_mul_of_nonneg_left h3 hC0
      _ = C * (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) * G := by ring
  have hfin₂ : ∀ S : ℝ, S ≤ K₂ * (1 / t) ^ N₂ → ∀ G : ℝ, 0 ≤ G →
      C * (S * G) ≤ C * (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) * G := fun S hS G hG => by
    have hx : (0 : ℝ) ≤ (1 / t) ^ (N₁ + N₂) := by positivity
    have hK : K₂ ≤ K₁ + K₂ := by linarith
    have h2 : K₂ * (1 / t) ^ N₂ ≤ (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) :=
      mul_le_mul hK hpow₂ (by positivity) (by linarith)
    have h3 : S * G ≤ ((K₁ + K₂) * (1 / t) ^ (N₁ + N₂)) * G :=
      mul_le_mul_of_nonneg_right (hS.trans h2) hG
    calc C * (S * G) ≤ C * (((K₁ + K₂) * (1 / t) ^ (N₁ + N₂)) * G) :=
          mul_le_mul_of_nonneg_left h3 hC0
      _ = C * (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) * G := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (W.norm_modeKernelSeries_le g hC0 hC (G := fun u v => Real.exp (-(u - v) ^ 2 / (4 * t)))
      hm₁ (fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).1) hp hq).trans (hfin₁ _ hs₁ _ hG4)
  · exact (W.norm_modeKernelSeries_le g hC0 hC (G := fun u v => Real.exp (-(u - v) ^ 2 / (4 * t)))
      hm₁ (fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).2) hp hq).trans (hfin₁ _ hs₁ _ hG4)
  · exact (W.norm_modeKernelSeries_le g hC0 hC (G := fun u v => Real.exp (-(u - v) ^ 2 / (8 * t)))
      hm₂ (fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).1) hp hq).trans (hfin₂ _ hs₂ _ hG8)
  · exact (W.norm_modeKernelSeries_le g hC0 hC (G := fun u v => Real.exp (-(u - v) ^ 2 / (8 * t)))
      hm₂ (fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).2) hp hq).trans (hfin₂ _ hs₂ _ hG8)

/-- **Continuity of the cylinder kernels and their `u`-derivatives** on `{u ≥ 0} × {v ≥ 0}`. -/
theorem continuousOn_apsCylinderKernel {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun pq : (ℝ × M) × (ℝ × M) => apsCylinderKernel W g o t pq.1 pq.2)
        {pq | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} ∧
      ContinuousOn (fun pq : (ℝ × M) × (ℝ × M) => apsCylinderKernelAdj W g o t pq.1 pq.2)
        {pq | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} ∧
      ContinuousOn (fun pq : (ℝ × M) × (ℝ × M) => apsCylinderKernelDu W g o t pq.1 pq.2)
        {pq | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} ∧
      ContinuousOn (fun pq : (ℝ × M) × (ℝ × M) => apsCylinderKernelAdjDu W g o t pq.1 pq.2)
        {pq | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} := by
  obtain ⟨C, hC0, hC⟩ := W.exists_norm_pairKernel_le g
  obtain ⟨K₁, N₁, -, hb₁⟩ := exists_apsCylinder_offDiag_uniform_bound g o
  obtain ⟨K₂, N₂, -, hb₂⟩ := exists_apsCylinderDu_offDiag_uniform_bound g o
  obtain ⟨m₁, hm₁, -, hm₁0, hd₁⟩ := hb₁ t ht ht1
  obtain ⟨m₂, hm₂, -, hm₂0, hd₂⟩ := hb₂ t ht ht1
  have hG4 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.exp (-(u - v) ^ 2 / (4 * t)) ≤ 1 :=
    fun u v _ _ => c13_gauss_le_one ht 4 (by norm_num) u v
  have hG8 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.exp (-(u - v) ^ 2 / (8 * t)) ≤ 1 :=
    fun u v _ _ => c13_gauss_le_one ht 8 (by norm_num) u v
  exact ⟨W.continuousOn_modeKernelSeries g hC0 hC hm₁ hm₁0 hG4
      (fun i => continuous_apsHeatKernel _ t) (fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).1),
    W.continuousOn_modeKernelSeries g hC0 hC hm₁ hm₁0 hG4
      (fun i => continuous_apsHeatKernelAdj _ t) (fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).2),
    W.continuousOn_modeKernelSeries g hC0 hC hm₂ hm₂0 hG8
      (fun i => continuous_apsHeatKernelDu _ t) (fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).1),
    W.continuousOn_modeKernelSeries g hC0 hC hm₂ hm₂0 hG8
      (fun i => continuous_apsHeatKernelAdjDu _ t)
      (fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).2)⟩

/-- **`u`-derivatives of the cylinder kernels**: for `0 < t ≤ 1`, `u > 0`, `v ≥ 0`,
`∂_u K_t((u,y),(v,y')) = K^{(u)}_t((u,y),(v,y'))`, for both kernels. -/
theorem hasDerivAt_apsCylinderKernel {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {u v : ℝ} (hu : 0 < u)
    (hv : 0 ≤ v) (y y' : M) :
    HasDerivAt (fun w => apsCylinderKernel W g o t (w, y) (v, y'))
        (apsCylinderKernelDu W g o t (u, y) (v, y')) u ∧
      HasDerivAt (fun w => apsCylinderKernelAdj W g o t (w, y) (v, y'))
        (apsCylinderKernelAdjDu W g o t (u, y) (v, y')) u := by
  obtain ⟨C, hC0, hC⟩ := W.exists_norm_pairKernel_le g
  obtain ⟨K₁, N₁, -, hb₁⟩ := exists_apsCylinder_offDiag_uniform_bound g o
  obtain ⟨K₂, N₂, -, hb₂⟩ := exists_apsCylinderDu_offDiag_uniform_bound g o
  obtain ⟨m₁, hm₁, -, -, hd₁⟩ := hb₁ t ht ht1
  obtain ⟨m₂, hm₂, -, hm₂0, hd₂⟩ := hb₂ t ht ht1
  have hG8 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.exp (-(u - v) ^ 2 / (8 * t)) ≤ 1 :=
    fun u v _ _ => c13_gauss_le_one ht 8 (by norm_num) u v
  exact ⟨W.hasDerivAt_modeKernelSeries g hC0 hC hm₁ hm₂ hm₂0 hG8
      (fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).1)
      (fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).1)
      (fun i u v _ => hasDerivAt_apsHeatKernel _ ht u v) hu hv y y',
    W.hasDerivAt_modeKernelSeries g hC0 hC hm₁ hm₂ hm₂0 hG8
      (fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).2)
      (fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).2)
      (fun i u v _ => hasDerivAt_apsHeatKernelAdj _ ht u v) hu hv y y'⟩

end CylinderWhitneyKernel

/-! ### The odd half of the APS cylinder kernels (APS step A2.4(b))

`B_odd = S B_ev S⁻¹` with `S = Collar.evenOddStar`, so the odd-part kernels are the mode series
over the eigenforms `S φ_i` with the same one-dimensional kernels `k_{λ_i}`. The star is a pointwise
isometry, so the odd mode densities equal the even ones and all bounds carry over. -/

section CylinderWhitneyKernelOdd
open SpectralEta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]
  (W : Whitney.Data E M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (o : ManifoldOrientation 𝓘(ℝ, E) M 3)

omit [T2Space M] [CompactSpace M] in
/-- The star identification preserves pointwise densities: `|Sφ(y)|² = |φ(y)|²`. -/
theorem oddPairDensity_evenOddStar
    (φ : DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 2) (y : M) :
    oddPairDensity g (Collar.evenOddStar g o φ) y = pairDensity g φ y := by
  obtain ⟨f, w⟩ := φ
  rw [Collar.evenOddStar_apply]
  unfold oddPairDensity pairDensity
  simp only
  rw [metricExteriorInnerAt_metricHodgeStar3Two, metricExteriorInnerAt_metricHodgeStar3Zero,
    add_comm]

/-- **The odd APS cylinder kernel of `D*D`** in Whitney coordinates. -/
def apsCylinderKernelOdd (t : ℝ) : ℝ × M → ℝ × M →
    Whitney.Data.OddFibre W.n →L[ℝ] Whitney.Data.OddFibre W.n :=
  W.oddModeKernelSeries g (fun i => apsHeatKernel (evenSigEigenvalue g o i) t)
    (fun i => Collar.evenOddStar g o (evenSigForm g o i))

/-- **The odd APS cylinder kernel of `DD*`** in Whitney coordinates. -/
def apsCylinderKernelOddAdj (t : ℝ) : ℝ × M → ℝ × M →
    Whitney.Data.OddFibre W.n →L[ℝ] Whitney.Data.OddFibre W.n :=
  W.oddModeKernelSeries g (fun i => apsHeatKernelAdj (evenSigEigenvalue g o i) t)
    (fun i => Collar.evenOddStar g o (evenSigForm g o i))

/-- `∂_u` of the odd `D*D` cylinder kernel. -/
def apsCylinderKernelOddDu (t : ℝ) : ℝ × M → ℝ × M →
    Whitney.Data.OddFibre W.n →L[ℝ] Whitney.Data.OddFibre W.n :=
  W.oddModeKernelSeries g (fun i => apsHeatKernelDu (evenSigEigenvalue g o i) t)
    (fun i => Collar.evenOddStar g o (evenSigForm g o i))

/-- `∂_u` of the odd `DD*` cylinder kernel. -/
def apsCylinderKernelOddAdjDu (t : ℝ) : ℝ × M → ℝ × M →
    Whitney.Data.OddFibre W.n →L[ℝ] Whitney.Data.OddFibre W.n :=
  W.oddModeKernelSeries g (fun i => apsHeatKernelAdjDu (evenSigEigenvalue g o i) t)
    (fun i => Collar.evenOddStar g o (evenSigForm g o i))

private theorem c16_dom {k : evenSigIdx g o → ℝ → ℝ → ℝ} {m : evenSigIdx g o → ℝ}
    {G : ℝ → ℝ → ℝ}
    (h : ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k i u v| * Real.sqrt (evenModeDensity g o i y * evenModeDensity g o i y') ≤ m i * G u v) :
    ∀ i u v y y', 0 ≤ u → 0 ≤ v →
      |k i u v| * √(oddPairDensity g (Collar.evenOddStar g o (evenSigForm g o i)) y *
        oddPairDensity g (Collar.evenOddStar g o (evenSigForm g o i)) y') ≤ m i * G u v := by
  intro i u v y y' hu hv
  rw [oddPairDensity_evenOddStar, oddPairDensity_evenOddStar]
  exact h i u v y y' hu hv

/-- **Uniform Gaussian bounds for the odd cylinder kernels and their `u`-derivatives.** -/
theorem exists_norm_apsCylinderKernelOdd_le :
    ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p q : ℝ × M, 0 ≤ p.1 → 0 ≤ q.1 →
      ‖apsCylinderKernelOdd W g o t p q‖ ≤
        K * (1 / t) ^ N * Real.exp (-(p.1 - q.1) ^ 2 / (4 * t)) ∧
      ‖apsCylinderKernelOddAdj W g o t p q‖ ≤
        K * (1 / t) ^ N * Real.exp (-(p.1 - q.1) ^ 2 / (4 * t)) ∧
      ‖apsCylinderKernelOddDu W g o t p q‖ ≤
        K * (1 / t) ^ N * Real.exp (-(p.1 - q.1) ^ 2 / (8 * t)) ∧
      ‖apsCylinderKernelOddAdjDu W g o t p q‖ ≤
        K * (1 / t) ^ N * Real.exp (-(p.1 - q.1) ^ 2 / (8 * t)) := by
  obtain ⟨C, hC0, hC⟩ := W.exists_norm_oddPairKernel_le g
  obtain ⟨K₁, N₁, hK₁, hb₁⟩ := exists_apsCylinder_offDiag_uniform_bound g o
  obtain ⟨K₂, N₂, hK₂, hb₂⟩ := exists_apsCylinderDu_offDiag_uniform_bound g o
  refine ⟨C * (K₁ + K₂), N₁ + N₂, by positivity, fun t ht ht1 p q hp hq => ?_⟩
  obtain ⟨m₁, hm₁, hs₁, -, hd₁⟩ := hb₁ t ht ht1
  obtain ⟨m₂, hm₂, hs₂, -, hd₂⟩ := hb₂ t ht ht1
  have h1t : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hpow₁ : (1 / t) ^ N₁ ≤ (1 / t) ^ (N₁ + N₂) := pow_le_pow_right₀ h1t (by omega)
  have hpow₂ : (1 / t) ^ N₂ ≤ (1 / t) ^ (N₁ + N₂) := pow_le_pow_right₀ h1t (by omega)
  have hG4 := (Real.exp_pos (-(p.1 - q.1) ^ 2 / (4 * t))).le
  have hG8 := (Real.exp_pos (-(p.1 - q.1) ^ 2 / (8 * t))).le
  have hfin : ∀ (Kj : ℝ) (Nj : ℕ), 0 ≤ Kj → Kj ≤ K₁ + K₂ → (1 / t) ^ Nj ≤ (1 / t) ^ (N₁ + N₂) →
      ∀ S : ℝ, S ≤ Kj * (1 / t) ^ Nj → ∀ G : ℝ, 0 ≤ G →
      C * (S * G) ≤ C * (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) * G := fun Kj Nj hKj hKle hpow S hS G hG => by
    have h2 : Kj * (1 / t) ^ Nj ≤ (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) :=
      mul_le_mul hKle hpow (by positivity) (by linarith)
    have h3 : S * G ≤ ((K₁ + K₂) * (1 / t) ^ (N₁ + N₂)) * G :=
      mul_le_mul_of_nonneg_right (hS.trans h2) hG
    calc C * (S * G) ≤ C * (((K₁ + K₂) * (1 / t) ^ (N₁ + N₂)) * G) :=
          mul_le_mul_of_nonneg_left h3 hC0
      _ = C * (K₁ + K₂) * (1 / t) ^ (N₁ + N₂) * G := by ring
  have hf₁ := hfin K₁ N₁ hK₁ (by linarith) hpow₁ _ hs₁
  have hf₂ := hfin K₂ N₂ hK₂ (by linarith) hpow₂ _ hs₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (W.norm_oddModeKernelSeries_le g hC0 hC
      (G := fun u v => Real.exp (-(u - v) ^ 2 / (4 * t))) hm₁
      (c16_dom g o fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).1) hp hq).trans (hf₁ _ hG4)
  · exact (W.norm_oddModeKernelSeries_le g hC0 hC
      (G := fun u v => Real.exp (-(u - v) ^ 2 / (4 * t))) hm₁
      (c16_dom g o fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).2) hp hq).trans (hf₁ _ hG4)
  · exact (W.norm_oddModeKernelSeries_le g hC0 hC
      (G := fun u v => Real.exp (-(u - v) ^ 2 / (8 * t))) hm₂
      (c16_dom g o fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).1) hp hq).trans (hf₂ _ hG8)
  · exact (W.norm_oddModeKernelSeries_le g hC0 hC
      (G := fun u v => Real.exp (-(u - v) ^ 2 / (8 * t))) hm₂
      (c16_dom g o fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).2) hp hq).trans (hf₂ _ hG8)

private theorem c16_gauss_le_one {t : ℝ} (ht : 0 < t) (c : ℝ) (hc : 0 < c) (u v : ℝ) :
    Real.exp (-(u - v) ^ 2 / (c * t)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (u - v)])
    (by positivity))

/-- **Continuity of the odd cylinder kernels and their `u`-derivatives** on `{u ≥ 0} × {v ≥ 0}`. -/
theorem continuousOn_apsCylinderKernelOdd {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ContinuousOn (fun pq : (ℝ × M) × (ℝ × M) => apsCylinderKernelOdd W g o t pq.1 pq.2)
        {pq | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} ∧
      ContinuousOn (fun pq : (ℝ × M) × (ℝ × M) => apsCylinderKernelOddAdj W g o t pq.1 pq.2)
        {pq | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} ∧
      ContinuousOn (fun pq : (ℝ × M) × (ℝ × M) => apsCylinderKernelOddDu W g o t pq.1 pq.2)
        {pq | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} ∧
      ContinuousOn (fun pq : (ℝ × M) × (ℝ × M) => apsCylinderKernelOddAdjDu W g o t pq.1 pq.2)
        {pq | 0 ≤ pq.1.1 ∧ 0 ≤ pq.2.1} := by
  obtain ⟨C, hC0, hC⟩ := W.exists_norm_oddPairKernel_le g
  obtain ⟨K₁, N₁, -, hb₁⟩ := exists_apsCylinder_offDiag_uniform_bound g o
  obtain ⟨K₂, N₂, -, hb₂⟩ := exists_apsCylinderDu_offDiag_uniform_bound g o
  obtain ⟨m₁, hm₁, -, hm₁0, hd₁⟩ := hb₁ t ht ht1
  obtain ⟨m₂, hm₂, -, hm₂0, hd₂⟩ := hb₂ t ht ht1
  have hG4 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.exp (-(u - v) ^ 2 / (4 * t)) ≤ 1 :=
    fun u v _ _ => c16_gauss_le_one ht 4 (by norm_num) u v
  have hG8 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.exp (-(u - v) ^ 2 / (8 * t)) ≤ 1 :=
    fun u v _ _ => c16_gauss_le_one ht 8 (by norm_num) u v
  exact ⟨W.continuousOn_oddModeKernelSeries g hC0 hC hm₁ hm₁0 hG4
      (fun i => continuous_apsHeatKernel _ t)
      (c16_dom g o fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).1),
    W.continuousOn_oddModeKernelSeries g hC0 hC hm₁ hm₁0 hG4
      (fun i => continuous_apsHeatKernelAdj _ t)
      (c16_dom g o fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).2),
    W.continuousOn_oddModeKernelSeries g hC0 hC hm₂ hm₂0 hG8
      (fun i => continuous_apsHeatKernelDu _ t)
      (c16_dom g o fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).1),
    W.continuousOn_oddModeKernelSeries g hC0 hC hm₂ hm₂0 hG8
      (fun i => continuous_apsHeatKernelAdjDu _ t)
      (c16_dom g o fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).2)⟩

/-- **`u`-derivatives of the odd cylinder kernels** for `0 < t ≤ 1`, `u > 0`, `v ≥ 0`. -/
theorem hasDerivAt_apsCylinderKernelOdd {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {u v : ℝ}
    (hu : 0 < u) (hv : 0 ≤ v) (y y' : M) :
    HasDerivAt (fun w => apsCylinderKernelOdd W g o t (w, y) (v, y'))
        (apsCylinderKernelOddDu W g o t (u, y) (v, y')) u ∧
      HasDerivAt (fun w => apsCylinderKernelOddAdj W g o t (w, y) (v, y'))
        (apsCylinderKernelOddAdjDu W g o t (u, y) (v, y')) u := by
  obtain ⟨C, hC0, hC⟩ := W.exists_norm_oddPairKernel_le g
  obtain ⟨K₁, N₁, -, hb₁⟩ := exists_apsCylinder_offDiag_uniform_bound g o
  obtain ⟨K₂, N₂, -, hb₂⟩ := exists_apsCylinderDu_offDiag_uniform_bound g o
  obtain ⟨m₁, hm₁, -, -, hd₁⟩ := hb₁ t ht ht1
  obtain ⟨m₂, hm₂, -, hm₂0, hd₂⟩ := hb₂ t ht ht1
  have hG8 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.exp (-(u - v) ^ 2 / (8 * t)) ≤ 1 :=
    fun u v _ _ => c16_gauss_le_one ht 8 (by norm_num) u v
  exact ⟨W.hasDerivAt_oddModeKernelSeries g hC0 hC hm₁ hm₂ hm₂0 hG8
      (c16_dom g o fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).1)
      (c16_dom g o fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).1)
      (fun i u v _ => hasDerivAt_apsHeatKernel _ ht u v) hu hv y y',
    W.hasDerivAt_oddModeKernelSeries g hC0 hC hm₁ hm₂ hm₂0 hG8
      (c16_dom g o fun i u v y y' hu hv => (hd₁ i u v y y' hu hv).2)
      (c16_dom g o fun i u v y y' hu hv => (hd₂ i u v y y' hu hv).2)
      (fun i u v _ => hasDerivAt_apsHeatKernelAdj _ ht u v) hu hv y y'⟩

end CylinderWhitneyKernelOdd

end IndexTheory
