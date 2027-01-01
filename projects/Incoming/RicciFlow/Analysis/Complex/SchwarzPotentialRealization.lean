/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CurvedHolomorphicMapEnergy
import RicciFlow.Analysis.Complex.ComplexMixedTraceVolume
import RicciFlow.Analysis.Complex.CanonicalRealTangentJMap
import RicciFlow.Analysis.Complex.CanonicalKahlerParallelism
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
import RicciFlow.Analysis.Parabolic.ScalarRemovableEndAbsorption
import DifferentialGeometry.Tensor.Exterior.Pullback
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# Geometric inputs for Schwarz absorption

The original potential, half-real trace, physical volume and moving metric are
kept explicit. This module builds the geometric bounds required by removable-end
absorption. The canonical dC/Laplacian theorem is supplied separately.
-/
set_option linter.mathlibStandardSet true
set_option linter.style.header.license "No license is granted by this file."
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators ENNReal

namespace DifferentialGeometry.ComplexDifferential.SchwarzPotential
universe uE uF uM uN

section Geometry
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N]
/-- Canonical real smooth structure on the original complex source. -/
local instance sourceRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
/-- Canonical real smooth structure on the original complex target. -/
local instance targetRealManifold : IsManifold 𝓘(ℝ, F) ∞ N := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Native Hermitian and closed fundamental form; no parallel-J premise. -/
def IsKahler (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  (∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
    (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) ∧
  DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0

/-- Invariance of the actual alternating form under the canonical complex structure. -/
def IsReal11 (α : DifferentialForm 𝓘(ℝ, E) M 2) : Prop :=
  ∀ x v w, α x ![ComplexManifold.canonicalRealTangentJ x v,
    ComplexManifold.canonicalRealTangentJ x w] = α x ![v,w]

/-- Exact native dᶜ, with dᶜφ=-dφ∘J/2 and ddᶜ=i∂∂bar. -/
def IsDC (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : DifferentialForm 𝓘(ℝ, E) M 1) : Prop :=
  ∀ x v, β x ![v] = -(mvfderiv 𝓘(ℝ, E) φ x
    (ComplexManifold.canonicalRealTangentJ x v)) / 2

/-- Actual canonical fundamental form decomposed using the native dᶜ one-form. -/
def Potential (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : DifferentialForm 𝓘(ℝ, E) M 2) (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop :=
  ∃ β : DifferentialForm 𝓘(ℝ, E) M 1, IsDC φ β ∧
    ComplexManifold.canonicalFundamentalForm g = α + DifferentialForm.exteriorDerivative β

/-- Literal quadratic pullback of the fixed target metric. -/
def pullbackValue (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  h.inner (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v)

/-- The actual half-real-trace Schwarz quantity with the fixed normalization. -/
def traceQ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A M₀ : ℝ) (t : ℝ) (x : M) : ℝ :=
  Real.log (1 + CurvedMapEnergy.energy (g t) h f x) - A * φ t x + (1 + A*M₀)

/-- Positive reaction margin from potential domination and target curvature. -/
def eta (A c κ : ℝ) : ℝ := 2*A*c - 4*κ
/-- Exponential reaction coefficient for the normalized Schwarz quantity. -/
def reactionRate (A c κ M₀ : ℝ) : ℝ := eta A c κ * Real.exp (-A*M₀-(1+A*M₀))
/-- Constant source term in the Schwarz reaction inequality. -/
def reactionConstant (d : ℕ) (A c κ M₁ : ℝ) : ℝ := A*(M₁+2*d) + eta A c κ
/-- Explicit coefficient in the logarithmic-growth estimate. -/
def growthConstant (d : ℕ) (A M₀ c₀ Cθ q : ℝ) : ℝ :=
  Real.log (1+(d : ℝ)*Cθ/c₀) + q + 2*A*M₀+1
/-- Explicit physical cubic-moment bound from volume and trace mass. -/
def momentConstant (A M₀ V MS : ℝ) : ℝ := 24*(V+MS)+4*(2*A*M₀+1)^3*V

/-- Only actual geometric and potential inputs; no Schwarz or Laplacian conclusion. -/
structure FlowData (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (J : Set ℝ) (a b c M₀ M₁ : ℝ)
    (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (α : ℝ → DifferentialForm 𝓘(ℝ, E) M 2) : Prop where
  /-- An open neighborhood of the entire closed time slab. -/
  timeOpen : IsOpen J
  /-- A nontrivial closed slab contained in the time neighborhood. -/
  slab : a < b ∧ Icc a b ⊆ J
  /-- Positive domination and nonnegative potential bounds. -/
  positive : 0 < c ∧ 0 ≤ M₀ ∧ 0 ≤ M₁
  /-- Actual joint smoothness of the metric chart Gram coefficients. -/
  metricSmooth : ∀ (z : M) (i j : Fin (Module.finrank ℝ E)),
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => chartGramMatrix (g p.1) z p.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) z).baseSet)
  /-- The source metric is Hermitian with closed fundamental form at every time. -/
  sourceKahler : ∀ t ∈ J, IsKahler (g t)
  /-- The fixed target metric is Hermitian with closed fundamental form. -/
  targetKahler : IsKahler h
  /-- The actual map is smooth holomorphic. -/
  holomorphic : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f
  /-- The actual source metric satisfies the native Ricci evolution. -/
  ricci : CurvedMapEnergy.MetricEvolution g J
  /-- Joint smoothness of the actual potential. -/
  potentialSmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => φ p.1 p.2) (J ×ˢ univ)
  /-- The possibly time-dependent background is a real (1,1) form. -/
  backgroundReal11 : ∀ t ∈ J, IsReal11 (α t)
  /-- The actual fundamental form has the prescribed potential decomposition. -/
  decomposition : ∀ t ∈ J, Potential (g t) (α t) (φ t)
  /-- The background dominates the actual quadratic metric pullback. -/
  domination : ∀ t ∈ Icc a b, ∀ x v,
    c * pullbackValue h f x v ≤ α t x ![v, ComplexManifold.canonicalRealTangentJ x v]
  /-- A uniform bound for the actual potential on the slab. -/
  potentialBound : ∀ t ∈ Icc a b, ∀ x, |φ t x| ≤ M₀
  /-- A uniform bound for its first time derivative on the slab. -/
  timeBound : ∀ t ∈ Icc a b, ∀ x, |deriv (fun r => φ r x) t| ≤ M₁

/-- The first missing native supplier, including the actual ddC trace coefficient. -/
def DifferentialContract : Prop :=
  (∀ φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∃! β : DifferentialForm 𝓘(ℝ, E) M 1, IsDC φ β) ∧
  (∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (β : DifferentialForm 𝓘(ℝ, E) M 1), IsKahler g → IsDC φ β →
    IsReal11 (DifferentialForm.exteriorDerivative β) ∧
    ∀ x, ΔG g φ x = 2 * MixedTrace.complexTrace g (DifferentialForm.exteriorDerivative β) x) ∧
  (∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : DifferentialForm 𝓘(ℝ, E) M 2)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯), IsKahler g → IsReal11 α → Potential g α φ →
    ∀ x, ΔG g φ x = 2*(Module.finrank ℂ E : ℝ)-2*MixedTrace.complexTrace g α x)

/-- The actual normalized dᶜ supplier discharges the full original differential contract. -/
theorem differentialContract : DifferentialContract (E := E) (M := M) := by
  exact CanonicalKahlerPotential.differentialContract

/-- Compactness supplies a curvature constant before source/map/time data. -/
def CompactTargetContract : Prop :=
  ∀ (_ : CompactSpace N) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N),
    ∃ κ : ℝ, CurvedMapEnergy.TargetCurvatureBound h κ

/-- General curvature-bound version also covers the actual noncompact round chart. -/
def ReactionContract : Prop :=
  ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (κ : ℝ),
    CurvedMapEnergy.TargetCurvatureBound h κ →
  ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → N)
    (J : Set ℝ) (a b c M₀ M₁ : ℝ) (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (α : ℝ → DifferentialForm 𝓘(ℝ, E) M 2),
    FlowData g h f J a b c M₀ M₁ φ α →
    (∃ A : ℝ, 0 < A ∧ 0 < eta A c κ) ∧
    ∀ A : ℝ, 0 < A → 0 < eta A c κ →
      0 < reactionRate A c κ M₀ ∧ 0 ≤ reactionConstant (Module.finrank ℂ E) A c κ M₁ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => traceQ g h f φ A M₀ p.1 p.2) (J ×ˢ univ) ∧
      (∀ t ∈ J, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (traceQ g h f φ A M₀ t)) ∧
      ∀ t ∈ Icc a b, ∀ x,
        ΔG (g t) (φ t) x = 2*(Module.finrank ℂ E : ℝ)-2*MixedTrace.complexTrace (g t) (α t) x ∧
        c * CurvedMapEnergy.energy (g t) h f x ≤ MixedTrace.complexTrace (g t) (α t) x ∧
        1 ≤ traceQ g h f φ A M₀ t x ∧
        deriv (fun r => traceQ g h f φ A M₀ r x) t -
          laplacian (LeviCivita (g t)) (g t) (traceQ g h f φ A M₀ t) x ≤
          reactionConstant (Module.finrank ℂ E) A c κ M₁ -
          reactionRate A c κ M₀ * Real.exp (traceQ g h f φ A M₀ t x)

/-- Inverse trace from actual quadratic comparisons, with no trace premise. -/
def GrowthContract : Prop :=
  ∀ (g h₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (ell : M → ℝ) (c₀ Cθ q : ℝ), 0 < c₀ → 0 ≤ Cθ → 0 ≤ q → (∀ x, 1 ≤ ell x) →
    (∀ x v, c₀ * Real.exp (-q*ell x) * h₀.inner x v v ≤ g.inner x v v) →
    (∀ x v, pullbackValue h f x v ≤ Cθ * h₀.inner x v v) →
    (∀ x, CurvedMapEnergy.energy g h f x ≤
      ((Module.finrank ℂ E : ℝ)*Cθ/c₀) * Real.exp (q*ell x)) ∧
    ∀ (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A M₀ : ℝ), 0 ≤ A → 0 ≤ M₀ →
      (∀ x, |φ x| ≤ M₀) → ∀ x,
      Real.log (1+CurvedMapEnergy.energy g h f x)-A*φ x+(1+A*M₀) ≤
        growthConstant (Module.finrank ℂ E) A M₀ c₀ Cθ q * ell x

/-- Compact ambient smooth map controls the original quadratic form, including
its literal restriction to any regular open set of the same ambient manifold. -/
def AmbientContract : Prop :=
  ∀ (_ : CompactSpace M) (h₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ∃ Cθ : ℝ, 0 ≤ Cθ ∧ (∀ x v, pullbackValue h f x v ≤ Cθ*h₀.inner x v v) ∧
      ∀ Ω : TopologicalSpace.Opens M, ∀ (x : Ω) (v : TangentSpace 𝓘(ℝ, E) (x : M)),
        pullbackValue h f (x : M) v ≤ Cθ*h₀.inner (x : M) v v

/-- Compact target curvature is chosen independently of the source and map. -/
theorem compactTargetContract : CompactTargetContract (F := F) (N := N) := by
  intro hcompact h
  exact CurvedMapEnergy.exists_targetCurvatureBound h

omit [FiniteDimensional ℂ F] [T2Space M] [T2Space N] in
/-- A quadratic pullback bound controls the actual half-real trace. -/
theorem energy_le_of_quadratic_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N) (D : ℝ) (x : M)
    (hD : ∀ v, pullbackValue h f x v ≤ D * g.inner x v v) :
    CurvedMapEnergy.energy g h f x ≤ (Module.finrank ℂ E : ℝ) * D := by
  classical
  have hb (i : Fin (Module.finrank ℝ E)) :
      pullbackValue h f x (CurvedMapEnergy.frame g x i) ≤ D := by
    simpa [CurvedMapEnergy.frame_orthonormal] using
      hD (CurvedMapEnergy.frame g x i)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
  have hd : (Module.finrank ℝ E : ℝ) = 2 * (Module.finrank ℂ E : ℝ) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    norm_cast
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold CurvedMapEnergy.energy
  change (1 / 2 : ℝ) * ∑ i, pullbackValue h f x (CurvedMapEnergy.frame g x i) ≤ _
  rw [hd] at hs
  linarith

omit [FiniteDimensional ℂ F] [T2Space M] [T2Space N] in
/-- The exponential metric comparison gives the expected inverse trace factor. -/
theorem energy_le_of_metric_comparison
    (g h₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (ell : M → ℝ) (c₀ Cθ q : ℝ) (hc₀ : 0 < c₀) (hC : 0 ≤ Cθ)
    (hg : ∀ x v, c₀ * Real.exp (-q * ell x) * h₀.inner x v v ≤ g.inner x v v)
    (hf : ∀ x v, pullbackValue h f x v ≤ Cθ * h₀.inner x v v) (x : M) :
    CurvedMapEnergy.energy g h f x ≤
      ((Module.finrank ℂ E : ℝ) * Cθ / c₀) * Real.exp (q * ell x) := by
  have hpos : 0 < c₀ * Real.exp (-q * ell x) := mul_pos hc₀ (Real.exp_pos _)
  have hinv : (c₀ * Real.exp (-q * ell x))⁻¹ = Real.exp (q * ell x) / c₀ := by
    rw [mul_inv_rev, ← Real.exp_neg]
    simp only [neg_mul, neg_neg, div_eq_mul_inv]
  have hq (v : TangentSpace 𝓘(ℝ, E) x) :
      pullbackValue h f x v ≤ (Cθ / c₀ * Real.exp (q * ell x)) * g.inner x v v := by
    have hb : h₀.inner x v v ≤ (c₀ * Real.exp (-q * ell x))⁻¹ * g.inner x v v := by
      apply (mul_le_mul_iff_right₀ hpos).mp
      calc
        c₀ * Real.exp (-q * ell x) * h₀.inner x v v ≤ g.inner x v v := hg x v
        _ = c₀ * Real.exp (-q * ell x) * ((c₀ * Real.exp (-q * ell x))⁻¹ * g.inner x v v) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    have hm := (hf x v).trans (mul_le_mul_of_nonneg_left hb hC)
    rw [hinv] at hm
    convert hm using 1
    ring
  convert energy_le_of_quadratic_bound g h f (Cθ / c₀ * Real.exp (q * ell x)) x hq using 1
  ring

/-- The quantitative logarithmic estimate uses only a nonnegative trace bound. -/
theorem log_energy_growth {s D q ell A M₀ p : ℝ}
    (hs : 0 ≤ s) (hD : 0 ≤ D) (hq : 0 ≤ q) (hell : 1 ≤ ell)
    (hA : 0 ≤ A) (hM : 0 ≤ M₀) (hp : |p| ≤ M₀)
    (hbound : s ≤ D * Real.exp (q * ell)) :
    Real.log (1 + s) - A * p + (1+A * M₀) ≤
      (Real.log (1 + D) + q + 2 * A * M₀ + 1) * ell := by
  have he : 1 ≤ Real.exp (q * ell) := Real.one_le_exp (mul_nonneg hq (le_trans zero_le_one hell))
  have hmul : 1 + s ≤ (1 + D) * Real.exp (q * ell) := by nlinarith
  have hl := Real.log_le_log (by positivity : 0 < 1 + s) hmul
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hl
  have hlog : 0 ≤ Real.log (1 + D) := Real.log_nonneg (by linarith)
  have hab : -M₀ ≤ p := (abs_le.mp hp).1
  have hprod := mul_le_mul_of_nonneg_left hab hA
  have hz : 0 ≤ Real.log (1 + D) + 2 * A * M₀ + 1 := by positivity
  have hez := mul_le_mul_of_nonneg_left hell hz
  nlinarith

omit [FiniteDimensional ℂ F] [T2Space M] [T2Space N] in
/-- Original inverse-metric and logarithmic-growth conclusions with one sharp trace factor. -/
theorem growthContract : GrowthContract (E := E) (F := F) (M := M) (N := N) := by
  intro g h₀ h f ell c₀ Cθ q hc₀ hC hq hell hg hf
  have hb := energy_le_of_metric_comparison g h₀ h f ell c₀ Cθ q hc₀ hC hg hf
  refine ⟨hb, ?_⟩
  intro φ A M₀ hA hM hφ x
  exact log_energy_growth (CurvedMapEnergy.energy_nonneg g h f x)
    (by positivity) hq (hell x) hA hM (hφ x) (hb x)

omit [FiniteDimensional ℂ F] [T2Space M] [T2Space N] in
/-- The differential on an arbitrary tangent vector is controlled by its actual real trace. -/
theorem pullbackValue_le_energy (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    pullbackValue h f x v ≤ 2 * CurvedMapEnergy.energy g h f x * g.inner x v v := by
  classical
  let df := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x
  let c := fun i => g.inner x (CurvedMapEnergy.frame g x i) v
  let k := fun i => h.inner (f x) (df (CurvedMapEnergy.frame g x i)) (df v)
  let a := fun i => pullbackValue h f x (CurvedMapEnergy.frame g x i)
  let W := pullbackValue h f x v
  have he : W = ∑ i, c i * k i := by
    change h.inner (f x) (df v) (df v) = _
    conv_lhs => arg 1; rw [CurvedMapEnergy.eq_sum_frame g x v]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, smul_eq_mul]
    rfl
  have hp : g.inner x v v = ∑ i, (c i) ^ 2 := by
    rw [DifferentialGeometry.Geometry.Curvature.g_inner_eq_orthonormal_parseval_sum g x v v
      (CurvedMapEnergy.frame g x) (CurvedMapEnergy.frame_orthonormal g x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [g.symm x v]
    exact (pow_two _).symm
  have hk : ∑ i, (k i) ^ 2 ≤ (∑ i, a i) * W := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq h (f x) _ _
  have hv : 0 ≤ g.inner x v v := metric_inner_self_nonneg g x v
  have hW : 0 ≤ W := metric_inner_self_nonneg h (f x) (df v)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c k
  rw [← he, ← hp] at hcs
  have hm := mul_le_mul_of_nonneg_left hk hv
  have hs : 2 * CurvedMapEnergy.energy g h f x = ∑ i, a i := by
    dsimp [CurvedMapEnergy.energy, a, pullbackValue]
    ring
  rw [hs]
  change W ≤ (∑ i, a i) * g.inner x v v
  by_cases hz : W = 0
  · rw [hz]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => metric_inner_self_nonneg h (f x) _) hv
  · have hwpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hz)
    nlinarith

omit [FiniteDimensional ℂ F] [T2Space N] in
/-- A smooth map from the original compact ambient manifold supplies a quadratic bound. -/
theorem ambientContract : AmbientContract (E := E) (F := F) (M := M) (N := N) := by
  intro hcompact h₀ h f hf
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (CurvedMapEnergy.energy_contMDiff h₀ h f hf).continuous.continuousOn
  let D := max 0 C
  have hD : 0 ≤ D := le_max_left _ _
  have hS (x : M) : CurvedMapEnergy.energy h₀ h f x ≤ D := by
    have hb := hC x (mem_univ x)
    rw [Real.norm_eq_abs, abs_of_nonneg (CurvedMapEnergy.energy_nonneg h₀ h f x)] at hb
    exact hb.trans (le_max_right _ _)
  have hbound (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
      pullbackValue h f x v ≤ (2 * D) * h₀.inner x v v := by
    exact (pullbackValue_le_energy h₀ h f x v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS x) (by norm_num))
        (metric_inner_self_nonneg h₀ x v))
  exact ⟨2 * D, by positivity, hbound, fun _ x v => hbound x v⟩

/-- A positive domination constant always permits a strictly positive reaction margin. -/
theorem exists_positive_eta {c κ : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ 0 < eta A c κ := by
  refine ⟨(2 * |κ| + 1) / c, div_pos (by positivity) hc, ?_⟩
  unfold eta
  have hcancel : (2 * |κ| + 1) / c * c = 2 * |κ| + 1 := div_mul_cancel₀ _ hc.ne'
  have hab := le_abs_self κ
  nlinarith

/-- Positivity and the additive source constant follow from the literal geometric bounds. -/
theorem reaction_constants {d : ℕ} {A c κ M₀ M₁ : ℝ}
    (hA : 0 < A) (he : 0 < eta A c κ) (hM₁ : 0 ≤ M₁) :
    0 < reactionRate A c κ M₀ ∧ 0 ≤ reactionConstant d A c κ M₁ := by
  constructor
  · exact mul_pos he (Real.exp_pos _)
  · exact add_nonneg (mul_nonneg hA.le (add_nonneg hM₁ (by positivity))) he.le

/-- The normalized quantity is at least one, including at a zero of map energy. -/
theorem one_le_schwarz {s A M₀ p : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hp : p ≤ M₀) :
    1 ≤ Real.log (1 + s) - A * p + (1 + A * M₀) := by
  have hl : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
  have ha := mul_le_mul_of_nonneg_left hp hA
  linarith

/-- Scalar reaction algebra with exactly the half-real trace and actual potential bounds. -/
theorem reaction_algebra {d : ℕ} {s T L v A c κ M₀ M₁ p : ℝ}
    (hs : 0 ≤ s) (hA : 0 < A) (he : 0 < eta A c κ)
    (hp : -M₀ ≤ p) (hv : -M₁ ≤ v) (hT : c * s ≤ T) (hL : L ≤ 4 * κ * s) :
    L - A * (v - (2 * (d : ℝ) - 2 * T)) ≤
      reactionConstant d A c κ M₁ - reactionRate A c κ M₀ *
        Real.exp (Real.log (1 + s) - A * p + (1 + A * M₀)) := by
  have hexp : Real.exp (-A * M₀ - (1 + A * M₀)) *
      Real.exp (Real.log (1 + s) - A * p + (1 + A * M₀)) =
      (1 + s) * Real.exp (-A * (M₀ + p)) := by
    rw [← Real.exp_add]
    have ha : -A * M₀ - (1 + A * M₀) +
        (Real.log (1 + s) - A * p + (1 + A * M₀)) =
        Real.log (1 + s) + (-A * (M₀ + p)) := by ring
    rw [ha, Real.exp_add, Real.exp_log (by positivity)]
  have hsmall : Real.exp (-A * (M₀ + p)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hmul := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 1 + s by positivity)
  rw [mul_one] at hmul
  have heq : reactionRate A c κ M₀ *
      Real.exp (Real.log (1 + s) - A * p + (1 + A * M₀)) ≤ eta A c κ * (1 + s) := by
    unfold reactionRate
    rw [mul_assoc, hexp]
    exact mul_le_mul_of_nonneg_left hmul he.le
  have ht := mul_le_mul_of_nonneg_left hT hA.le
  have htime := mul_le_mul_of_nonneg_left hv hA.le
  unfold reactionConstant eta at *
  nlinarith

/-- The cubic logarithm is controlled by the original nonnegative trace. -/
theorem log_one_add_cube_le {s : ℝ} (hs : 0 ≤ s) :
    Real.log (1 + s) ^ 3 ≤ 6 * (1 + s) := by
  have hl : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
  have h := Real.pow_div_factorial_le_exp (Real.log (1 + s)) hl 3
  rw [Real.exp_log (by positivity)] at h
  norm_num at h
  linarith

/-- The actual normalized Schwarz expression has a cubic bound without smoothness of the trace. -/
theorem schwarz_cube_le {s A M₀ p : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hM : 0 ≤ M₀) (hp : |p| ≤ M₀) :
    0 ≤ (Real.log (1 + s) - A * p + (1 + A * M₀)) ^ 3 ∧
    (Real.log (1 + s) - A * p + (1 + A * M₀)) ^ 3 ≤
      24 * (1 + s) + 4 * (2 * A * M₀ + 1) ^ 3 := by
  let l := Real.log (1 + s)
  let b := 2 * A * M₀ + 1
  have hl : 0 ≤ l := Real.log_nonneg (by linarith)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hupper : l - A * p + (1 + A * M₀) ≤ l + b := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 hA
    dsimp [b]
    linarith
  have hnonneg : 0 ≤ l - A * p + (1 + A * M₀) := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hp).2 hA
    linarith
  have hc : (l + b) ^ 3 ≤ 4 * l ^ 3 + 4 * b ^ 3 := by
    nlinarith [mul_nonneg (add_nonneg hl hb) (sq_nonneg (l - b))]
  have hpow := pow_le_pow_left₀ hnonneg hupper 3
  have hlog := log_one_add_cube_le hs
  exact ⟨pow_nonneg hnonneg _, by dsimp [l, b] at *; linarith⟩

variable [SigmaCompactSpace M]
/-- The original Borel measurable structure used for physical volume. -/
local instance volumeMeasurableSpace : MeasurableSpace M := borel M
/-- The chosen physical measurable structure is exactly Borel. -/
local instance volumeBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Actual physical mass to cubic moment, also usable on genuine measurable domains. -/
def MomentContract : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (f : M → N) (Ω : Set M) (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A M₀ V MS : ℝ),
    MeasurableSet Ω → 0 ≤ A → 0 ≤ M₀ → 0 ≤ V → 0 ≤ MS →
    (∀ x ∈ Ω, |φ x| ≤ M₀) →
    riemannianVolumeMeasure 𝓘(ℝ, E) M g Ω < ⊤ →
    (riemannianVolumeMeasure 𝓘(ℝ, E) M g Ω).toReal ≤ V →
    IntegrableOn (CurvedMapEnergy.energy g h f) Ω (riemannianVolumeMeasure 𝓘(ℝ, E) M g) →
    (∫ x in Ω, CurvedMapEnergy.energy g h f x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤ MS →
    let Q := fun x => Real.log (1+CurvedMapEnergy.energy g h f x)-A*φ x+(1+A*M₀)
    IntegrableOn (fun x => Q x^3) Ω (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
    (∫ x in Ω, Q x^3 ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤ momentConstant A M₀ V MS

omit [FiniteDimensional ℂ F] [T2Space N] in
/-- Finite physical volume and original trace mass produce the cubic moment. -/
theorem momentContract : MomentContract (E := E) (F := F) (M := M) (N := N) := by
  intro g h f Ω φ A M₀ V MS hΩ hA hM hV hMS hφ hfinite hvol hint hmass
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let S := CurvedMapEnergy.energy g h f
  let Q := fun x => Real.log (1 + S x) - A * φ x + (1 + A * M₀)
  let B := fun x => 24 * (1 + S x) + 4 * (2 * A * M₀ + 1) ^ 3
  have hconst (r : ℝ) : Integrable (fun _ : M => r) (μ.restrict Ω) :=
    integrableOn_const hfinite.ne
  have hBi : Integrable B (μ.restrict Ω) :=
    ((hconst 1).add hint).const_mul 24 |>.add (hconst _)
  have hSm : AEMeasurable S (μ.restrict Ω) := hint.aestronglyMeasurable.aemeasurable
  have hφm : AEMeasurable (fun x => φ x) (μ.restrict Ω) :=
    φ.contMDiff.continuous.measurable.aemeasurable
  have hQm : AEStronglyMeasurable (fun x => Q x ^ 3) (μ.restrict Ω) := by
    exact (((aemeasurable_const.add hSm).log.sub (hφm.const_mul A)).add_const _).pow_const
      3 |>.aestronglyMeasurable
  have hQB : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ Q x ^ 3 ∧ Q x ^ 3 ≤ B x := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact schwarz_cube_le (CurvedMapEnergy.energy_nonneg g h f x) hA hM (hφ x hx)
  have hQi : Integrable (fun x => Q x ^ 3) (μ.restrict Ω) :=
    hBi.mono' hQm (hQB.mono fun x hx => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  refine ⟨hQi, ?_⟩
  have hle := integral_mono_ae hQi hBi (hQB.mono fun _ hx => hx.2)
  have hcalc : (∫ x, B x ∂μ.restrict Ω) =
      24 * ((μ Ω).toReal + ∫ x in Ω, S x ∂μ) +
        4 * (2 * A * M₀ + 1) ^ 3 * (μ Ω).toReal := by
    have h₁ : Integrable (fun x => 1 + S x) (μ.restrict Ω) := (hconst 1).add hint
    have h₂ : Integrable (fun x => 24 * (1 + S x)) (μ.restrict Ω) := h₁.const_mul 24
    dsimp only [B]
    rw [integral_add h₂ (hconst _), integral_const_mul,
      integral_add (hconst 1) (show Integrable S (μ.restrict Ω) from hint),
      setIntegral_const, setIntegral_const]
    simp only [smul_eq_mul, mul_one, Measure.real]
    ring
  rw [hcalc] at hle
  dsimp [momentConstant]
  have hb : 0 ≤ 4 * (2 * A * M₀ + 1) ^ 3 := by positivity
  have hv := mul_le_mul_of_nonneg_left hvol hb
  change (∫ x, Q x ^ 3 ∂μ.restrict Ω) ≤ _
  linarith

/-- Produced pullback form, half-real trace, normalized mixed top form and actual
physical chart integral. No cohomological or nonsmooth current identity is inferred. -/
def PullbackMassContract : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (f : M → N), IsKahler g → IsKahler h → ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f →
    ∃ θ : DifferentialForm 𝓘(ℝ, E) M 2,
      (∀ x v w, θ x ![v,w] = ComplexManifold.canonicalFundamentalForm h (f x)
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x w]) ∧
      IsReal11 θ ∧ (∀ x, MixedTrace.complexTrace g θ x = CurvedMapEnergy.energy g h f x) ∧
      (∀ x, MixedTrace.realTrace g θ x = 2*CurvedMapEnergy.energy g h f x) ∧
      (∀ n : ℕ, Module.finrank ℂ E = n+1 → ∀ x,
        CurvedMapEnergy.energy g h f x •
          (((n+1).factorial : ℝ)⁻¹ • MixedTrace.exteriorPower
            (ComplexManifold.canonicalFundamentalForm g x) (n+1)) =
          MixedTrace.mixedTop n (θ x) (ComplexManifold.canonicalFundamentalForm g x)) ∧
      (∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ → HasCompactSupport ψ →
        Integrable (fun x => ψ x*CurvedMapEnergy.energy g h f x)
          (riemannianVolumeMeasure 𝓘(ℝ, E) M g)) ∧
      (∀ (n : ℕ) (_hd : Module.finrank ℂ E = n+1)
        (chart : OpenPartialHomeomorph M E),
        chart ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M →
        ∀ (basis : Module.Basis (Fin (2*(n+1))) ℝ E), MixedTrace.IsComplexPairedBasis basis →
        ∀ ψ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ chart.source →
        let coef := MixedTrace.chartCoefficient chart basis (fun x =>
          MixedTrace.mixedTop n (θ x) (ComplexManifold.canonicalFundamentalForm g x))
        IntegrableOn (fun z => ψ (chart.symm z)*coef z) chart.target basis.addHaar ∧
        (∫ x, ψ x*CurvedMapEnergy.energy g h f x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) =
          ∫ z in chart.target, ψ (chart.symm z)*coef z ∂basis.addHaar)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, E) ∞ M]
  [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space M] [T2Space N] [SigmaCompactSpace M] in
/-- Complex smoothness preserves the original charts after restriction of scalars. -/
theorem contMDiff_real_of_complex {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
  intro x
  have hx := hf x
  rw [contMDiffAt_iff] at hx ⊢
  refine ⟨hx.1, ?_⟩
  simpa only [mfld_simps] using hx.2.restrict_scalars ℝ

/-- The literal pullback of the target fundamental form. -/
def pullbackForm (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) : DifferentialForm 𝓘(ℝ, E) M 2 :=
  DifferentialForm.pullback f (contMDiff_real_of_complex hf)
    (ComplexManifold.canonicalFundamentalForm h)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] in
/-- The pullback evaluation has precisely the original tangent derivatives. -/
theorem pullbackForm_apply (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    pullbackForm h f hf x ![v, w] = ComplexManifold.canonicalFundamentalForm h (f x)
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x w] := by
  simp only [pullbackForm, DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] in
/-- Holomorphic pullback is a real (1,1) form in the original complex atlas. -/
theorem pullbackForm_real11 (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (hh : IsKahler h) :
    IsReal11 (pullbackForm h f hf) := by
  intro x v w
  simp only [pullbackForm_apply,
    ComplexManifold.canonicalRealTangentJ_mfderiv (hf.mdifferentiable (by simp) x),
    ComplexManifold.canonicalFundamentalForm_apply h hh.1]
  rw [hh.1]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] in
/-- Its twisted diagonal is exactly the actual target metric pullback. -/
theorem pullbackForm_twisted (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (hh : IsKahler h)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    pullbackForm h f hf x ![v, ComplexManifold.canonicalRealTangentJ x v] =
      pullbackValue h f x v := by
  rw [pullbackForm_apply, ComplexManifold.canonicalFundamentalForm_apply h hh.1,
    ComplexManifold.canonicalRealTangentJ_mfderiv (hf.mdifferentiable (by simp) x), hh.1]
  rfl

omit [FiniteDimensional ℂ F] [T2Space M] [T2Space N] [SigmaCompactSpace M] in
/-- The half-real trace of the produced pullback form is the native map energy. -/
theorem complexTrace_pullbackForm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (hh : IsKahler h) (x : M) :
    MixedTrace.complexTrace g (pullbackForm h f hf) x = CurvedMapEnergy.energy g h f x := by
  classical
  let basis := smoothOrthoFrameBasis g x
  have hG : MixedTrace.metricGram g x basis = 1 := by
    ext i j
    simpa only [MixedTrace.metricGram, basis, smoothOrthoFrameBasis_apply,
      CurvedMapEnergy.frame, Matrix.one_apply] using CurvedMapEnergy.frame_orthonormal g x i j
  rw [MixedTrace.complexTrace_eq_inverseGram g _ (pullbackForm_real11 h f hf hh) x basis,
    hG, inv_one, Matrix.one_mul]
  change (∑ i, pullbackForm h f hf x
    ![basis i, ComplexManifold.canonicalRealTangentJ x (basis i)]) / 2 = _
  simp only [pullbackForm_twisted h f hf hh]
  unfold CurvedMapEnergy.energy
  simp only [basis, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame, pullbackValue]
  ring

omit [FiniteDimensional ℂ F] [T2Space M] [T2Space N] [SigmaCompactSpace M] in
/-- Quadratic domination gives the precise half-real trace inequality. -/
theorem energy_mul_le_complexTrace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (f : M → N)
    (α : DifferentialForm 𝓘(ℝ, E) M 2) (hα : IsReal11 α) (c : ℝ) (x : M)
    (hc : ∀ v, c * pullbackValue h f x v ≤
      α x ![v, ComplexManifold.canonicalRealTangentJ x v]) :
    c * CurvedMapEnergy.energy g h f x ≤ MixedTrace.complexTrace g α x := by
  classical
  let basis := smoothOrthoFrameBasis g x
  have hG : MixedTrace.metricGram g x basis = 1 := by
    ext i j
    simpa only [MixedTrace.metricGram, basis, smoothOrthoFrameBasis_apply,
      CurvedMapEnergy.frame, Matrix.one_apply] using CurvedMapEnergy.frame_orthonormal g x i j
  rw [MixedTrace.complexTrace_eq_inverseGram g α hα x basis, hG, inv_one, Matrix.one_mul]
  change c * CurvedMapEnergy.energy g h f x ≤ (∑ i,
    α x ![basis i, ComplexManifold.canonicalRealTangentJ x (basis i)]) / 2
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc (basis i))
  rw [← Finset.mul_sum] at hs
  unfold CurvedMapEnergy.energy
  simp only [basis, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame, pullbackValue] at hs ⊢
  linarith

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
/-- The zero potential has its actual zero dC one-form. -/
theorem isDC_zero : IsDC (0 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (0 : DifferentialForm 𝓘(ℝ, E) M 1) := by
  intro x v
  simp

omit [FiniteDimensional ℂ E] [T2Space M] [SigmaCompactSpace M] in
/-- A metric's own fundamental form gives the exact zero-potential decomposition. -/
theorem potential_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Potential g (ComplexManifold.canonicalFundamentalForm g) 0 := by
  refine ⟨0, isDC_zero, ?_⟩
  have hzero := (DifferentialForm.exteriorDerivativeLinearMap
    (IM := 𝓘(ℝ, E)) (M := M) 1).map_zero
  change DifferentialForm.exteriorDerivative (0 : DifferentialForm 𝓘(ℝ, E) M 1) = 0 at hzero
  rw [hzero, add_zero]

omit [T2Space M] [SigmaCompactSpace M] in
private theorem metricFlat_invertible (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    (g.inner x).IsInvertible := by
  let e := ((metricFlatMap g x).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  ext v z
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
private theorem raised_inverse (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (θ : DifferentialForm 𝓘(ℝ, E) M 2) (x : M) :
    MixedTrace.raisedEndomorphism g θ x = ((g.inner x).inverse.comp
      (θ.twistedBilinear ComplexManifold.canonicalRealTangentJ x)).toLinearMap := by
  ext v
  apply (metricFlatMap g x).injective
  ext z
  rw [metricFlatMap_apply, MixedTrace.inner_raisedEndomorphism, metricFlatMap_apply]
  change _ = (g.inner x ((g.inner x).inverse
    (θ.twistedBilinear ComplexManifold.canonicalRealTangentJ x v))) z
  rw [(metricFlat_invertible g x).self_apply_inverse]
  exact (θ.twistedBilinear_apply _ x v z).symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- A fixed smooth two-form has smooth trace in the original smooth moving metric. -/
theorem complexTrace_joint_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (J : Set ℝ) (hJ : IsOpen J)
    (hg : ∀ z : M, ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) z p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) z).baseSet))
    (θ : DifferentialForm 𝓘(ℝ, E) M 2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => MixedTrace.complexTrace (g p.1) θ p.2) (J ×ˢ univ) := by
  have hm :=
    DifferentialGeometry.Geometry.Curvature.metricCLMSection_jointContMDiffOn_of_chartGram_on g J hg
  have hi := ContMDiffOn.clm_bundle_inverse
    (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (V₁ := TangentSpace 𝓘(ℝ, E))
    (V₂ := fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (b := fun p : ℝ × M => p.2) (φ := fun p : ℝ × M => (g p.1).inner p.2) hm
    (fun p _ => metricFlat_invertible (g p.1) p.2)
  have ht := (θ.contMDiff_twistedBilinear ComplexManifold.canonicalRealTangentJ).comp
    (contMDiff_snd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (Prod.snd : ℝ × M → M))
  have hA := ContMDiffOn.clm_bundle_comp
    (F₁ := E) (F₂ := E →L[ℝ] ℝ) (F₃ := E)
    (V₁ := TangentSpace 𝓘(ℝ, E))
    (V₂ := fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (V₃ := TangentSpace 𝓘(ℝ, E))
    (b := fun p : ℝ × M => p.2)
    (ψ := fun p : ℝ × M => ((g p.1).inner p.2).inverse)
    (φ := fun p : ℝ × M => θ.twistedBilinear ComplexManifold.canonicalRealTangentJ p.2)
    hi ht.contMDiffOn
  intro p hp
  have hh := ((hA p hp).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)).trace_bundle
  have hh' := hh.div_const (2 : ℝ)
  apply hh'.contMDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [] with q
    rw [MixedTrace.complexTrace, MixedTrace.realTrace, raised_inverse]
  · rw [MixedTrace.complexTrace, MixedTrace.realTrace, raised_inverse]

omit [FiniteDimensional ℂ F] [T2Space M] [T2Space N] [SigmaCompactSpace M] in
/-- Smoothness of the actual time-dependent map energy in the original product manifold. -/
theorem energy_joint_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (f : M → N) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (hh : IsKahler h)
    (J : Set ℝ) (hJ : IsOpen J)
    (hg : ∀ z : M, ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) z p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) z).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => CurvedMapEnergy.energy (g p.1) h f p.2) (J ×ˢ univ) := by
  simpa only [complexTrace_pullbackForm _ h f hf hh] using
    complexTrace_joint_contMDiffOn g J hJ hg (pullbackForm h f hf)

omit [FiniteDimensional ℂ F] [T2Space N] [SigmaCompactSpace M] in
/-- Every fixed-time Schwarz quantity is smooth on the original source manifold. -/
theorem traceQ_contMDiff
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (f : M → N) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A M₀ t : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (traceQ g h f φ A M₀ t) := by
  exact ((CurvedMapEnergy.log_energy_contMDiff (g t) h f
    (contMDiff_real_of_complex hf)).sub (contMDiff_const.mul (φ t).contMDiff)).add
      contMDiff_const

omit [FiniteDimensional ℂ F] [T2Space N] [SigmaCompactSpace M] in
/-- Joint smoothness is produced from the actual moving metric and potential coefficients. -/
theorem traceQ_joint_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (f : M → N) (J : Set ℝ) (a b c M₀ M₁ : ℝ)
    (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (α : ℝ → DifferentialForm 𝓘(ℝ, E) M 2)
    (H : FlowData g h f J a b c M₀ M₁ φ α) (A : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => traceQ g h f φ A M₀ p.1 p.2) (J ×ˢ univ) := by
  have hs := energy_joint_contMDiffOn g h f H.holomorphic H.targetKahler
    J H.timeOpen H.metricSmooth
  have hl : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Real.log (1 + CurvedMapEnergy.energy (g p.1) h f p.2))
      (J ×ˢ univ) := by
    intro p hp
    have hpos : 0 < 1 + CurvedMapEnergy.energy (g p.1) h f p.2 := by
      linarith [CurvedMapEnergy.energy_nonneg (g p.1) h f p.2]
    exact (Real.contDiffAt_log.mpr hpos.ne').contMDiffAt.comp_contMDiffWithinAt p
      (contMDiffWithinAt_const.add (hs p hp))
  exact (hl.sub (contMDiffOn_const.mul H.potentialSmooth)).add contMDiffOn_const

omit [SigmaCompactSpace M] in
/-- Closed canonical Hermitian forms give the actual holomorphic parallel structures. -/
theorem isHolomorphicFor_canonical (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (hg : IsKahler g) (hh : IsKahler h)
    (f : M → N) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    CurvedMapEnergy.IsHolomorphicFor g h
      (CanonicalKahler.parallelComplexStructure g hg.1 hg.2)
      (CanonicalKahler.parallelComplexStructure h hh.1 hh.2) f := by
  refine ⟨contMDiff_real_of_complex hf, ?_⟩
  intro x v
  exact ComplexManifold.canonicalRealTangentJ_mfderiv (hf.mdifferentiable (by simp) x) v

omit [SigmaCompactSpace M] in
/-- The native Ricci evolution and canonical Kähler structures produce the log-energy bound. -/
theorem log_energy_evolution_le
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (f : M → N) (J : Set ℝ) (a b c M₀ M₁ : ℝ)
    (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (α : ℝ → DifferentialForm 𝓘(ℝ, E) M 2)
    (H : FlowData g h f J a b c M₀ M₁ φ α) (κ : ℝ)
    (hκ : CurvedMapEnergy.TargetCurvatureBound h κ) (t : ℝ) (ht : t ∈ J) (x : M) :
    deriv (fun r => Real.log (1 + CurvedMapEnergy.energy (g r) h f x)) t -
      laplacian (LeviCivita (g t)) (g t)
        (fun y => Real.log (1 + CurvedMapEnergy.energy (g t) h f y)) x ≤
      4 * κ * CurvedMapEnergy.energy (g t) h f x := by
  obtain ⟨l, r, htr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (H.timeOpen.mem_nhds ht)
  let JM := fun s (hs : s ∈ Ioo l r) => CanonicalKahler.parallelComplexStructure
    (g s) (H.sourceKahler s (hsub hs)).1 (H.sourceKahler s (hsub hs)).2
  let JN := CanonicalKahler.parallelComplexStructure h H.targetKahler.1 H.targetKahler.2
  have he := CurvedMapEnergy.evolutionContract l r (htr.1.trans htr.2) g h f JM JN
    (fun s hs => H.ricci s (hsub hs))
    (fun s hs => isHolomorphicFor_canonical (g s) h (H.sourceKahler s (hsub hs))
      H.targetKahler f H.holomorphic)
  exact ((he.2.2.2.2 κ hκ t htr x).2).trans (sub_le_self _
    (div_nonneg (CurvedMapEnergy.jetEnergy_nonneg (g t) h f x) (sq_nonneg _)))

omit [FiniteDimensional ℂ F] [T2Space N] [SigmaCompactSpace M] in
/-- The first time derivative of the potential comes from its actual joint smoothness. -/
theorem potential_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (f : M → N) (J : Set ℝ) (a b c M₀ M₁ : ℝ)
    (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (α : ℝ → DifferentialForm 𝓘(ℝ, E) M 2)
    (H : FlowData g h f J a b c M₀ M₁ φ α) (t : ℝ) (ht : t ∈ J) (x : M) :
    HasDerivAt (fun r => φ r x) (deriv (fun r => φ r x) t) t := by
  have hat := H.potentialSmooth.contMDiffAt (x := (t, x))
    ((H.timeOpen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hl := hat.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((contMDiffAt_iff_contDiffAt.mp hl).differentiableAt (by simp)).hasDerivAt

omit [T2Space N] [SigmaCompactSpace M] in
/-- The actual parabolic operator on Q retains the potential's time and spatial derivatives. -/
theorem traceQ_evolution_identity
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (f : M → N) (J : Set ℝ) (a b c M₀ M₁ : ℝ)
    (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (α : ℝ → DifferentialForm 𝓘(ℝ, E) M 2)
    (H : FlowData g h f J a b c M₀ M₁ φ α) (A t : ℝ) (ht : t ∈ J) (x : M) :
    deriv (fun r => traceQ g h f φ A M₀ r x) t -
      laplacian (LeviCivita (g t)) (g t) (traceQ g h f φ A M₀ t) x =
    deriv (fun r => Real.log (1 + CurvedMapEnergy.energy (g r) h f x)) t -
      laplacian (LeviCivita (g t)) (g t)
        (fun y => Real.log (1 + CurvedMapEnergy.energy (g t) h f y)) x -
      A * deriv (fun r => φ r x) t + A * ΔG (g t) (φ t) x := by
  have hl := CurvedMapEnergy.log_energy_contMDiff (g t) h f
    (contMDiff_real_of_complex H.holomorphic)
  have hm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => A * φ t y) :=
    contMDiff_const.mul (φ t).contMDiff
  have htime := ((CurvedMapEnergy.hasDerivAt_log_energy g h f x t (H.ricci t ht x)).sub
    ((potential_hasDerivAt g h f J a b c M₀ M₁ φ α H t ht x).const_mul A)).add_const
      (1 + A * M₀)
  change HasDerivAt (fun r => traceQ g h f φ A M₀ r x)
    (CurvedMapEnergy.sourceRicci (g t) h f x /
      (1 + CurvedMapEnergy.energy (g t) h f x) - A * deriv (fun r => φ r x) t) t at htime
  have hq : traceQ g h f φ A M₀ t =
      fun y => (Real.log (1 + CurvedMapEnergy.energy (g t) h f y) - A * φ t y) -
        (-(1 + A * M₀)) := by
    funext y
    unfold traceQ
    ring
  rw [htime.deriv, hq, laplacian_sub_const (LeviCivita (g t)) (g t)
    (-(1 + A * M₀)) ((hl.sub hm).mdifferentiable (by simp)) x,
    laplacian_sub_at_of_contMDiffAt (LeviCivita (g t)) (g t) (hl x) (hm x)]
  have hscale := laplacian_smul_at (LeviCivita (g t)) (g t) A
    (Filter.Eventually.of_forall ((φ t).contMDiff.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt (g t) ((φ t).contMDiff x)).mdifferentiableAt (by simp))
  change laplacian (LeviCivita (g t)) (g t) (fun y => A * φ t y) x = _ at hscale
  rw [hscale, laplacian_levi_eq (g t) (φ t).contMDiff,
    (CurvedMapEnergy.hasDerivAt_log_energy g h f x t (H.ricci t ht x)).deriv]
  have hφ : (⟨(φ t : M → ℝ), (φ t).contMDiff⟩ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) = φ t := by
    ext y
    rfl
  rw [hφ]
  ring

omit [SigmaCompactSpace M] in
/-- For a zero potential, an actual geometric energy bound closes reaction directly from C4. -/
theorem zeroPotential_reaction_le
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (f : M → N) (J : Set ℝ) (a b c : ℝ)
    (α : ℝ → DifferentialForm 𝓘(ℝ, E) M 2)
    (H : FlowData g h f J a b c 0 0 (fun _ => 0) α) (κ : ℝ)
    (hκ : CurvedMapEnergy.TargetCurvatureBound h κ) (A : ℝ) (hA : 0 ≤ A)
    (t : ℝ) (ht : t ∈ Icc a b) (x : M)
    (htrace : c * CurvedMapEnergy.energy (g t) h f x ≤ (Module.finrank ℂ E : ℝ)) :
    deriv (fun r => traceQ g h f (fun _ => 0) A 0 r x) t -
      laplacian (LeviCivita (g t)) (g t) (traceQ g h f (fun _ => 0) A 0 t) x ≤
      reactionConstant (Module.finrank ℂ E) A c κ 0 -
        reactionRate A c κ 0 * Real.exp (traceQ g h f (fun _ => 0) A 0 t x) := by
  have hbase := log_energy_evolution_le g h f J a b c 0 0 (fun _ => 0) α H κ hκ
    t (H.slab.2 ht) x
  have hS := CurvedMapEnergy.energy_nonneg (g t) h f x
  have hpos : 0 < 1 + CurvedMapEnergy.energy (g t) h f x := by linarith
  have hrate : reactionRate A c κ 0 * Real.exp (traceQ g h f (fun _ => 0) A 0 t x) =
      eta A c κ * (1 + CurvedMapEnergy.energy (g t) h f x) := by
    have hq : traceQ g h f (fun _ => 0) A 0 t x =
        Real.log (1 + CurvedMapEnergy.energy (g t) h f x) + 1 := by simp [traceQ]
    rw [hq]
    simp only [reactionRate, mul_zero, zero_sub, add_zero]
    rw [mul_assoc, ← Real.exp_add]
    have he : -(1 : ℝ) + (Real.log (1 + CurvedMapEnergy.energy (g t) h f x) + 1) =
        Real.log (1 + CurvedMapEnergy.energy (g t) h f x) := by ring
    rw [he, Real.exp_log hpos]
  rw [hrate, traceQ_evolution_identity g h f J a b c 0 0 (fun _ => 0) α H A t
    (H.slab.2 ht) x]
  have hz : ΔG (g t) (0 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) x = 0 := by
    change ΔG (g t) (ContMDiffMap.const 0) x = 0
    exact Δ_g_const (g t) 0 x
  rw [hz]
  have htzero : deriv (fun r : ℝ => (0 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) x) t = 0 := by
    exact deriv_const t 0
  rw [htzero]
  have hm := mul_le_mul_of_nonneg_left htrace (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hA)
  dsimp [reactionConstant, eta]
  nlinarith

omit [SigmaCompactSpace M] in
private theorem reactionContract_of_differential
    (hd : DifferentialContract (E := E) (M := M)) :
    ReactionContract (E := E) (F := F) (M := M) (N := N) := by
  intro h κ hκ g f J a b c M₀ M₁ φ α H
  constructor
  · refine ⟨(2 * κ + 1) / c, div_pos (by linarith [hκ.1]) H.positive.1, ?_⟩
    have hc : c ≠ 0 := H.positive.1.ne'
    have he : eta ((2 * κ + 1) / c) c κ = 2 := by
      dsimp [eta]
      field_simp
      ring
    rw [he]
    norm_num
  · intro A hA heta
    have hl : 0 < reactionRate A c κ M₀ := mul_pos heta (Real.exp_pos _)
    have hC : 0 ≤ reactionConstant (Module.finrank ℂ E) A c κ M₁ := by
      dsimp [reactionConstant]
      exact add_nonneg (mul_nonneg hA.le (add_nonneg H.positive.2.2 (by positivity))) heta.le
    refine ⟨hl, hC, traceQ_joint_contMDiffOn g h f J a b c M₀ M₁ φ α H A,
      fun t _ => traceQ_contMDiff g h f H.holomorphic φ A M₀ t, ?_⟩
    intro t ht x
    have htJ := H.slab.2 ht
    have hD := hd.2.2 (g t) (α t) (φ t) (H.sourceKahler t htJ)
      (H.backgroundReal11 t htJ) (H.decomposition t htJ) x
    have hT := energy_mul_le_complexTrace (g t) h f (α t)
      (H.backgroundReal11 t htJ) c x (H.domination t ht x)
    have hS := CurvedMapEnergy.energy_nonneg (g t) h f x
    have hpos : 0 < 1 + CurvedMapEnergy.energy (g t) h f x := by linarith
    have hφ := abs_le.mp (H.potentialBound t ht x)
    have hQ : 1 ≤ traceQ g h f φ A M₀ t x := by
      have hlog := Real.log_nonneg (show 1 ≤ 1 + CurvedMapEnergy.energy (g t) h f x by
        linarith)
      have hu := mul_le_mul_of_nonneg_left hφ.2 hA.le
      dsimp [traceQ]
      linarith
    refine ⟨hD, hT, hQ, ?_⟩
    have hbase := log_energy_evolution_le g h f J a b c M₀ M₁ φ α H κ hκ t htJ x
    have htime := (abs_le.mp (H.timeBound t ht x)).1
    have hTmul := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * A by positivity)
    have htimemul := mul_le_mul_of_nonneg_left htime hA.le
    have hrate : reactionRate A c κ M₀ * Real.exp (traceQ g h f φ A M₀ t x) ≤
        eta A c κ * (1 + CurvedMapEnergy.energy (g t) h f x) := by
      have hx : -A * M₀ - (1 + A * M₀) + traceQ g h f φ A M₀ t x ≤
          Real.log (1 + CurvedMapEnergy.energy (g t) h f x) := by
        have hlow := mul_le_mul_of_nonneg_left hφ.1 hA.le
        dsimp [traceQ]
        linarith
      have hexp := Real.exp_le_exp.mpr hx
      rw [Real.exp_log hpos] at hexp
      rw [reactionRate, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left hexp heta.le
    rw [traceQ_evolution_identity g h f J a b c M₀ M₁ φ α H A t htJ x, hD]
    dsimp [reactionConstant, eta] at hrate ⊢
    nlinarith

omit [FiniteDimensional ℂ F] [T2Space N] in
/-- Produced smooth pullback, exact mixed volume and actual physical chart integration. -/
theorem pullbackMassContract : PullbackMassContract (E := E) (F := F) (M := M) (N := N) := by
  intro g h f hg hh hf
  refine ⟨pullbackForm h f hf, pullbackForm_apply h f hf,
    pullbackForm_real11 h f hf hh, complexTrace_pullbackForm g h f hf hh, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [MixedTrace.realTrace_eq_two_mul, complexTrace_pullbackForm g h f hf hh]
  · intro n hd x
    rw [← complexTrace_pullbackForm g h f hf hh]
    exact MixedTrace.complexTrace_smul_volumeForm hd g _ hg.1 (pullbackForm_real11 h f hf hh) x
  · intro ψ hψ hψc
    simpa only [complexTrace_pullbackForm g h f hf hh] using
      MixedTrace.integrable_mul_complexTrace g (pullbackForm h f hf) ψ hψ hψc
  · intro n hd chart hc basis hb ψ hψ hψc hψs
    simpa only [complexTrace_pullbackForm g h f hf hh] using
      MixedTrace.integral_mul_complexTrace_eq_chart hd g (pullbackForm h f hf) hg.1
        (pullbackForm_real11 h f hf hh) chart hc basis hb ψ hψ hψc hψs

/-- Full supply of the SAME actual absorption inputs and its pointwise trace consequence.
No desired reaction, cubic moment, or final trace estimate occurs in a premise. -/
def AbsorptionSupplyContract : Prop :=
  ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (κ : ℝ), CurvedMapEnergy.TargetCurvatureBound h κ →
  ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → N)
    (J : Set ℝ) (a b c M₀ M₁ : ℝ) (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (α : ℝ → DifferentialForm 𝓘(ℝ, E) M 2), FlowData g h f J a b c M₀ M₁ φ α →
  ∀ (h₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ell : M → ℝ) (c₀ Cθ q A V MS : ℝ),
    0 < c₀ → 0 ≤ Cθ → 0 ≤ q → 0 < A → 0 < eta A c κ → 0 ≤ V → 0 ≤ MS →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ell → (∀ x, 1 ≤ ell x) →
    (∀ t ∈ Icc a b, ∀ x v,
      c₀*Real.exp (-q*ell x)*h₀.inner x v v ≤ (g t).inner x v v) →
    (∀ x v, pullbackValue h f x v ≤ Cθ*h₀.inner x v v) →
    (∀ t ∈ Icc a b, let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
      μ univ < ⊤ ∧ (μ univ).toReal ≤ V ∧
      Integrable (CurvedMapEnergy.energy (g t) h f) μ ∧
      (∫ x, CurvedMapEnergy.energy (g t) h f x ∂μ) ≤ MS) →
    let C := reactionConstant (Module.finrank ℂ E) A c κ M₁
    let lam := reactionRate A c κ M₀
    let G := growthConstant (Module.finrank ℂ E) A M₀ c₀ Cθ q
    let M₃ := momentConstant A M₀ V MS
    ∃ Q : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (∀ t ∈ J, ∀ x, Q t x = traceQ g h f φ A M₀ t x) ∧
      0 ≤ C ∧ 0 < lam ∧ 0 ≤ G ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Q p.1 p.2) (J ×ˢ univ) ∧
      (∀ t ∈ Icc a b, ∀ x, 1 ≤ Q t x ∧ Q t x ≤ G*ell x) ∧
      (∀ t ∈ Icc a b, ∀ x, deriv (fun r => Q r x) t - ΔG (g t) (Q t) x ≤ C-lam*Real.exp (Q t x)) ∧
      (∀ t ∈ Icc a b, Integrable (fun x => Q t x^3) (riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)) ∧
        (∫ x, Q t x^3 ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)) ≤ M₃) ∧
      (∀ (B K : ℝ),
        (∀ t ∈ Icc a b, ∀ x, (1/2 : ℝ)*traceTimeDerivMetric 𝓘(ℝ, E) g t x ≤ B) →
        (∀ R : ℝ, IsCompact {x | ell x ≤ R}) →
        (∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal ((g t).inner x
          (gradFun (g t) ell x) (gradFun (g t) ell x))
          ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)) < ⊤ →
        max (Real.exp 1*(b-a)) ((1+C*(b-a))/lam) ≤ K →
        ∀ t ∈ Ioc a b, ∀ x, Q t x ≤ Real.log (K/(t-a)) ∧
          CurvedMapEnergy.energy (g t) h f x ≤ Real.exp (A*M₀-(1+A*M₀))*K/(t-a))

private theorem absorptionSupplyContract_of_reaction
    (hr : ReactionContract (E := E) (F := F) (M := M) (N := N)) :
    AbsorptionSupplyContract (E := E) (F := F) (M := M) (N := N) := by
  intro h κ hκ g f J a b c M₀ M₁ φ α H h₀ ell c₀ Cθ q A V MS
    hc₀ hCθ hq hA heta hV hMS hell hellpos hlower hupper hmass
  let Q : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := fun t =>
    ⟨traceQ g h f φ A M₀ t, traceQ_contMDiff g h f H.holomorphic φ A M₀ t⟩
  have hrA := (hr h κ hκ g f J a b c M₀ M₁ φ α H).2 A hA heta
  have hG : 0 ≤ growthConstant (Module.finrank ℂ E) A M₀ c₀ Cθ q := by
    have hh : 0 ≤ (Module.finrank ℂ E : ℝ) * Cθ / c₀ := by positivity
    have hl := Real.log_nonneg (show 1 ≤ 1 + (Module.finrank ℂ E : ℝ) * Cθ / c₀ by
      linarith)
    dsimp [growthConstant]
    have hM := H.positive.2.1
    positivity
  have hQB : ∀ t ∈ Icc a b, ∀ x, 1 ≤ Q t x ∧
      Q t x ≤ growthConstant (Module.finrank ℂ E) A M₀ c₀ Cθ q * ell x := by
    intro t ht x
    refine ⟨(hrA.2.2.2.2 t ht x).2.2.1, ?_⟩
    exact (growthContract (g t) h₀ h f ell c₀ Cθ q hc₀ hCθ hq hellpos
      (hlower t ht) hupper).2 (φ t) A M₀ hA.le H.positive.2.1
        (H.potentialBound t ht) x
  have hPDE : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun r => Q r x) t - ΔG (g t) (Q t) x ≤
        reactionConstant (Module.finrank ℂ E) A c κ M₁ -
          reactionRate A c κ M₀ * Real.exp (Q t x) := by
    intro t ht x
    have hL := laplacian_levi_eq (g t) (Q t).contMDiff x
    have heq : (⟨(Q t : M → ℝ), (Q t).contMDiff⟩ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) = Q t := by
      ext y
      rfl
    rw [heq] at hL
    rw [← hL]
    exact (hrA.2.2.2.2 t ht x).2.2.2
  have hM : ∀ t ∈ Icc a b,
      Integrable (fun x => Q t x^3) (riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)) ∧
      (∫ x, Q t x^3 ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)) ≤
        momentConstant A M₀ V MS := by
    intro t ht
    have hm := hmass t ht
    simpa [Q, traceQ, IntegrableOn] using momentContract (g t) h f univ (φ t)
      A M₀ V MS MeasurableSet.univ hA.le H.positive.2.1 hV hMS
      (fun x _ => H.potentialBound t ht x) hm.1 hm.2.1
      (by simpa using hm.2.2.1) (by simpa using hm.2.2.2)
  refine ⟨Q, fun _ _ _ => rfl, hrA.2.1, hrA.1, hG, hrA.2.2.1, hQB, hPDE, hM, ?_⟩
  intro B K hrate hproper henergy hK
  have hb := Analysis.Parabolic.removableEnd_exponential_absorption g J H.timeOpen
    H.metricSmooth a b B (growthConstant (Module.finrank ℂ E) A M₀ c₀ Cθ q)
    (reactionConstant (Module.finrank ℂ E) A c κ M₁) (reactionRate A c κ M₀)
    (momentConstant A M₀ V MS) K H.slab.1 H.slab.2 hG hrA.2.1 hrA.1
    hrate ell hell hellpos hproper henergy Q hrA.2.2.1 hQB hPDE hM hK
  intro t ht x
  refine ⟨hb t ht x, ?_⟩
  have hpos : 0 < K := lt_of_lt_of_le
    (mul_pos (Real.exp_pos _) (sub_pos.mpr H.slab.1)) ((le_max_left _ _).trans hK)
  have htx : 0 < t - a := sub_pos.mpr ht.1
  have hS : 0 < 1 + CurvedMapEnergy.energy (g t) h f x := by
    linarith [CurvedMapEnergy.energy_nonneg (g t) h f x]
  have hφ := mul_le_mul_of_nonneg_left
    (abs_le.mp (H.potentialBound t ⟨ht.1.le, ht.2⟩ x)).2 hA.le
  have hlog : Real.log (1 + CurvedMapEnergy.energy (g t) h f x) ≤
      Real.log (K / (t - a)) + (A * M₀ - (1 + A * M₀)) := by
    have hh := hb t ht x
    change Real.log (1 + CurvedMapEnergy.energy (g t) h f x) - A * φ t x +
      (1 + A * M₀) ≤ _ at hh
    linarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hS, Real.exp_add, Real.exp_log (div_pos hpos htx)] at he
  calc
    CurvedMapEnergy.energy (g t) h f x ≤ 1 + CurvedMapEnergy.energy (g t) h f x := by
      linarith
    _ ≤ K / (t - a) * Real.exp (A * M₀ - (1 + A * M₀)) := he
    _ = Real.exp (A * M₀ - (1 + A * M₀)) * K / (t - a) := by ring

omit [SigmaCompactSpace M] in
/-- The geometric potential identity produces the full nonlinear Schwarz reaction law. -/
theorem reactionContract : ReactionContract (E := E) (F := F) (M := M) (N := N) :=
  reactionContract_of_differential differentialContract

/-- All actual moving-metric absorption inputs and the pointwise trace estimate are produced. -/
theorem absorptionSupplyContract :
    AbsorptionSupplyContract (E := E) (F := F) (M := M) (N := N) :=
  absorptionSupplyContract_of_reaction reactionContract

/-- The complete conjunction of all eight original geometric producer contracts. -/
def NativeContract : Prop :=
  DifferentialContract (E := E) (M := M) ∧ CompactTargetContract (F := F) (N := N) ∧
  ReactionContract (E := E) (F := F) (M := M) (N := N) ∧
  GrowthContract (E := E) (F := F) (M := M) (N := N) ∧
  AmbientContract (E := E) (F := F) (M := M) (N := N) ∧
  MomentContract (E := E) (F := F) (M := M) (N := N) ∧
  PullbackMassContract (E := E) (F := F) (M := M) (N := N) ∧
  AbsorptionSupplyContract (E := E) (F := F) (M := M) (N := N)
/-- All eight original geometric producers, with their dependency hypotheses discharged. -/
theorem nativeContract : NativeContract (E := E) (F := F) (M := M) (N := N) :=
  ⟨differentialContract, compactTargetContract, reactionContract, growthContract,
    ambientContract, momentContract, pullbackMassContract, absorptionSupplyContract⟩

end Geometry

/-- Literal whole original geometry; independent model and manifold universes. -/
def GeometricFamily : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (N : Type uN) [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [T2Space N],
    NativeContract (E := E) (F := F) (M := M) (N := N)
/-- The complete original geometry at independent source and target universes. -/
theorem geometricFamily : GeometricFamily.{uE, uF, uM, uN} := by
  intro E _ _ _ F _ _ _ M _ _ _ _ _ N _ _ _ _
  exact nativeContract (E := E) (F := F) (M := M) (N := N)

end DifferentialGeometry.ComplexDifferential.SchwarzPotential

noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.ComplexDifferential.SchwarzPotential
universe uE uF uM uN

/-- Literal frozen curved round metric and actual shrinking Ricci solution. -/
def ShrinkingRoundConsumer : Prop :=
  let h := CurvedMapEnergy.roundMetric
  let g := CurvedMapEnergy.shrinkingMetric
  let φ := fun _ : ℝ => (0 : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯)
  let α := fun t => ComplexManifold.canonicalFundamentalForm (g t)
  let Q := traceQ g h id φ 4 0
  FlowData g h id (Ioo (-1/8 : ℝ) (1/8)) 0 (1/16) (7/8) 0 0 φ α ∧
  CurvedMapEnergy.TargetCurvatureBound h 1 ∧
  (∀ t ∈ Icc (0 : ℝ) (1/16), ∀ z v,
    (7/8 : ℝ)*h.inner z v v ≤ (g t).inner z v v ∧
    pullbackValue h id z v = h.inner z v v) ∧
  eta 4 (7/8) 1 = 3 ∧ reactionConstant 1 4 (7/8) 1 0 = 11 ∧
  reactionRate 4 (7/8) 1 0 = 3/Real.exp 1 ∧
  (∀ t ∈ Icc (0 : ℝ) (1/16), ∀ z,
    Q t z = Real.log (1+(1-2*t)⁻¹)+1 ∧ 1 ≤ Q t z ∧
    Q t z ≤ Real.log (1+8/7)+1 ∧
    deriv (fun s => Q s z) t - laplacian (LeviCivita (g t)) (g t) (Q t) z ≤
      11-(3/Real.exp 1)*Real.exp (Q t z)) ∧
  (∀ t ∈ Icc (0 : ℝ) (1/16),
    let μ := riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (g t)
    μ univ = ENNReal.ofReal (4*Real.pi*(1-2*t)) ∧
    Integrable (CurvedMapEnergy.energy (g t) h id) μ ∧
    (∫ z, CurvedMapEnergy.energy (g t) h id z ∂μ) = 4*Real.pi ∧
    Integrable (fun z => Q t z^3) μ ∧ (∫ z, Q t z^3 ∂μ) ≤ 208*Real.pi) ∧
  CurvedMapEnergy.energy (g 0) h id 0 = 1 ∧
  deriv (fun t => (g t).inner (0 : ℂ) (1 : ℂ) (1 : ℂ)) 0 = -8

/-- Genuine nonlinear map and rank loss; actual regular open disk and restricted
physical volume/mass are produced, not left as assumptions. -/
def RankLossConsumer : Prop :=
  let h := CurvedMapEnergy.roundMetric
  let h₀ := euclideanMetric (E := ℂ)
  let g := fun _ : ℝ => h₀
  let f := fun z : ℂ => z^2
  let φ := fun _ : ℝ => (0 : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯)
  let α := fun _ : ℝ => ComplexManifold.canonicalFundamentalForm h₀
  let D := Metric.ball (0 : ℂ) 2
  let Q := traceQ g h f φ 40 0
  FlowData g h f univ 0 1 (1/16) 0 0 φ α ∧
  CurvedMapEnergy.TargetCurvatureBound h 1 ∧ IsOpen D ∧ (0 : ℂ) ∈ D ∧ (1 : ℂ) ∈ D ∧
  (∀ z v, pullbackValue h f z v ≤ 16*h₀.inner z v v) ∧
  (∀ z, CurvedMapEnergy.energy h₀ h f z =
    16*Complex.normSq z/(1+(Complex.normSq z)^2)^2) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
    1 ≤ Q t z ∧ Q t z ≤ Real.log 17+1 ∧
    deriv (fun s => Q s z) t-laplacian (LeviCivita h₀) h₀ (Q t) z ≤
      81-(1/Real.exp 1)*Real.exp (Q t z)) ∧
  (let μ := riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ h₀;
    μ D = ENNReal.ofReal (4*Real.pi) ∧
    IntegrableOn (CurvedMapEnergy.energy h₀ h f) D μ ∧
    0 < (∫ z in D, CurvedMapEnergy.energy h₀ h f z ∂μ) ∧
    (∫ z in D, CurvedMapEnergy.energy h₀ h f z ∂μ) ≤ 64*Real.pi ∧
    IntegrableOn (fun z => Q 0 z^3) D μ ∧
    (∫ z in D, Q 0 z^3 ∂μ) ≤ 1648*Real.pi) ∧
  CurvedMapEnergy.energy h₀ h f 0 = 0 ∧ CurvedMapEnergy.energy h₀ h f 1 = 4 ∧
  CurvedMapEnergy.jetEnergy h₀ h f 0 = 64 ∧
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f 0 = 0 ∧ Q 0 1 > Q 0 0

/-- Actual ddC normalization, including a nonconstant nonzero-Hessian potential.
The one-form is produced; neither ddC nor the Laplacian identity is an input. -/
def NonconstantPotentialConsumer : Prop :=
  let g := euclideanMetric (E := ℂ)
  ∃ φ : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯,
    (∀ z, φ z = Complex.normSq z/2) ∧
    Potential g (0 : DifferentialForm 𝓘(ℝ, ℂ) ℂ 2) φ ∧
    ∀ z, ΔG g φ z = 2

/-- Fixed alpha is an exact specialization of the time-dependent interpretation. -/
def FixedAlphaConsumer : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M],
  letI : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
  ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (α₀ : DifferentialForm 𝓘(ℝ, E) M 2)
    (J : Set ℝ), (∀ t ∈ J, IsKahler (g t)) → IsReal11 α₀ →
    (∀ t ∈ J, Potential (g t) α₀ (φ t)) →
    ∀ t ∈ J, ∀ x, ΔG (g t) (φ t) x =
      2*(Module.finrank ℂ E : ℝ)-2*MixedTrace.complexTrace (g t) α₀ x

/-- Inhabited complex rank zero, actual physical volume one and a complete
nonvacuous absorption application with ell=1 on the one-point native carrier. -/
def RankZeroConsumer : Prop :=
  let E := Model 0
  let h := euclideanMetric (E := E)
  let g := fun _ : ℝ => h
  let φ := fun _ : ℝ => (0 : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
  let α := fun _ : ℝ => ComplexManifold.canonicalFundamentalForm h
  let Q := traceQ g h id φ 1 0
  Nonempty E ∧ FlowData g h id univ 0 1 1 0 0 φ α ∧
  CurvedMapEnergy.TargetCurvatureBound h 0 ∧
  (∀ t x, CurvedMapEnergy.energy (g t) h id x = 0 ∧ Q t x = 1) ∧
  riemannianVolumeMeasure 𝓘(ℝ, E) E h univ = 1 ∧
  (∀ R : ℝ, IsCompact {_x : E | (1 : ℝ) ≤ R}) ∧
  (∫⁻ _t in Icc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal
    (h.inner x (gradFun h (fun _ => 1) x) (gradFun h (fun _ => 1) x))
    ∂riemannianVolumeMeasure 𝓘(ℝ, E) E h) = 0 ∧
  (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : E, Q t x ≤ Real.log ((2*Real.exp 1)/t))

/-- Empty original open carrier, kept distinct from inhabited rank zero. -/
def EmptyConsumer : Prop :=
  let Ω : TopologicalSpace.Opens (Model 1) := ⊥
  let g := euclideanMetric (E := Model 1)
  IsEmpty Ω ∧
  riemannianVolumeMeasure 𝓘(ℝ, Model 1) (Model 1) g (Ω : Set (Model 1)) = 0 ∧
  (∫ _x in (Ω : Set (Model 1)), (1 : ℝ)^3
    ∂riemannianVolumeMeasure 𝓘(ℝ, Model 1) (Model 1) g) = 0 ∧
  (∀ t ∈ Ioc (0 : ℝ) 1, ∀ _x : Ω, (1 : ℝ) ≤ Real.log ((2*Real.exp 1)/t))

/-- Every actual conformal complex plane is Kähler for the canonical complex structure. -/
theorem plane_isKahler (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    IsKahler (conformalEuclideanMetric ψ hψ) := by
  let J := CurvedMapEnergy.planeParallelComplex ψ hψ
  have hJ : J.field = fun z => ComplexManifold.canonicalRealTangentJ z := by
    funext z
    ext v
    exact (CanonicalKahler.canonicalJ_model z v).symm
  have hg : CanonicalKahler.Hermitian (conformalEuclideanMetric ψ hψ) := by
    intro z v w
    rw [← congrFun hJ z]
    exact J.isometry z v w
  refine ⟨hg, CanonicalKahler.closed_of_global_parallel _ hg ?_⟩
  have hh := J.parallel
  rw [hJ] at hh
  exact hh

/-- The metric's canonical fundamental form is an actual real (1,1) form. -/
theorem plane_fundamental_real11 (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    IsReal11 (ComplexManifold.canonicalFundamentalForm (conformalEuclideanMetric ψ hψ)) := by
  intro z v w
  simp only [ComplexManifold.canonicalFundamentalForm_apply _ (plane_isKahler ψ hψ).1]
  exact (plane_isKahler ψ hψ).1 z _ _

/-- Primitive Schwarz inputs for the original shrinking stereographic round solution. -/
theorem shrinking_flowData :
    FlowData CurvedMapEnergy.shrinkingMetric CurvedMapEnergy.roundMetric id
      (Ioo (-1/8 : ℝ) (1/8)) 0 (1/16) (7/8) 0 0 (fun _ => 0)
      (fun t => ComplexManifold.canonicalFundamentalForm (CurvedMapEnergy.shrinkingMetric t)) := by
  have ht {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 16)) : t ∈ Ioo (-1/8 : ℝ) (1/8) := by
    constructor <;> linarith [ht.1, ht.2]
  have hk (t : ℝ) : IsKahler (CurvedMapEnergy.shrinkingMetric t) :=
    plane_isKahler _ _
  refine ⟨isOpen_Ioo, ⟨by norm_num, fun t h => ht h⟩, ⟨by norm_num, le_rfl, le_rfl⟩,
    ?_, fun t _ => hk t, plane_isKahler _ _, contMDiff_id,
    CurvedMapEnergy.shrinkingMetric_evolution, contMDiffOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro z i j
    have hm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × ℂ => chartGramMatrix CurvedMapEnergy.roundMetric z p.2 i j)
        (Ioo (-1/8 : ℝ) (1/8) ×ˢ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z).baseSet) :=
      (chartGramMatrix_entry_contMDiffOn CurvedMapEnergy.roundMetric z i j).comp
        contMDiff_snd.contMDiffOn (fun _ hp => hp.2)
    have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × ℂ => (1 - 2 * p.1) *
          chartGramMatrix CurvedMapEnergy.roundMetric z p.2 i j)
        (Ioo (-1/8 : ℝ) (1/8) ×ˢ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z).baseSet) :=
      (contMDiff_const.sub (contMDiff_const.mul contMDiff_fst)).contMDiffOn.mul hm
    apply hc.congr
    intro p hp
    simp only [chartGramMatrix_apply]
    erw [CurvedMapEnergy.shrinkingMetric_inner]
    rw [CurvedMapEnergy.roundScale_eq hp.1]
  · intro t ht
    exact plane_fundamental_real11 _ _
  · intro t ht
    exact potential_zero _
  · intro t htime z v
    rw [ComplexManifold.canonicalFundamentalForm_apply _ (hk t).1, (hk t).1]
    have hnonneg := metric_inner_self_nonneg CurvedMapEnergy.roundMetric z v
    simp only [pullbackValue, mfderiv_id, ContinuousLinearMap.id_apply]
    change (7/8 : ℝ) * CurvedMapEnergy.roundMetric.inner z (show ℂ from v) v ≤ _
    erw [CurvedMapEnergy.shrinkingMetric_inner]
    rw [CurvedMapEnergy.roundScale_eq (ht htime)]
    nlinarith [htime.2]
  · intro t ht x
    simp
  · intro t ht x
    simp

/-- The actual volume of a conformal plane metric has its real-dimensional density. -/
theorem plane_volume_density (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (conformalEuclideanMetric ψ hψ) =
      (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (Real.exp (2 * ψ z))) := by
  let q := euclideanMetric (E := ℂ)
  let g := conformalEuclideanMetric ψ hψ
  let basis := Complex.orthonormalBasisOneI
  have hq (z : ℂ) : MixedTrace.metricGram q z basis.toBasis = 1 := by
    ext i j
    exact basis.inner_eq_ite i j
  have hg (z : ℂ) : MixedTrace.metricGram g z basis.toBasis =
      Real.exp (2 * ψ z) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    change Real.exp (2 * ψ z) * inner ℝ (basis i) (basis j) = _
    rw [basis.inner_eq_ite]
    rfl
  have hd (z : ℂ) : riemannianVolumeDensity q g z = Real.exp (2 * ψ z) := by
    rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio q g z basis.toBasis,
      hg, hq, Matrix.det_smul, Matrix.det_one]
    simp only [Fintype.card_fin, mul_one, div_one]
    exact Real.sqrt_sq (Real.exp_pos _).le
  rw [riemannianVolumeMeasure_eq_withDensity q g]
  simp_rw [hd]
  rw [riemannianVolumeMeasure_euclideanMetric]

/-- The genuine radial density of the stereographic round metric is integrable. -/
theorem round_density_integrable :
    Integrable (fun z : ℂ => 4 / (1 + Complex.normSq z)^2) := by
  have hi := (integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume)
    (r := 4) (by norm_num)).const_mul 4
  convert hi using 1
  funext z
  rw [Complex.normSq_eq_norm_sq]
  norm_num [Real.rpow_neg, Real.rpow_natCast, div_eq_mul_inv]

/-- The noncompact stereographic round plane has exactly physical area four pi. -/
theorem round_density_integral :
    (∫ z : ℂ, 4 / (1 + Complex.normSq z)^2) = 4 * Real.pi := by
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => -2 / (1 + x^2))
      (4 * r / (1 + r^2)^2) r := by
    have hh := (hasDerivAt_const r (-2 : ℝ)).div
      (((hasDerivAt_id r).pow 2).const_add 1)
      (show 1 + (id ^ 2) r ≠ 0 by change 1 + r^2 ≠ 0; positivity)
    change HasDerivAt (fun x : ℝ => -2 / (1 + x^2))
      ((0 * (1 + r^2) - -2 * (2 * r^1 * 1)) / (1 + r^2)^2) r at hh
    convert hh using 1
    ring
  have ht : Tendsto (fun r : ℝ => 1 + r^2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide))
  have hlim : Tendsto (fun r : ℝ => -2 / (1 + r^2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
      ht.inv_tendsto_atTop.const_mul (-2 : ℝ)
  have hr : (∫ r : ℝ in Ioi 0, 4 * r / (1 + r^2)^2) = 2 := by
    convert integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r)
      (fun r hr => div_nonneg (mul_nonneg (by norm_num) hr.le) (sq_nonneg _)) hlim
      using 1
    norm_num
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * (4 / (1 + |p.1|^2)^2) := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
      simp_rw [Complex.normSq_eq_norm_sq, Complex.norm_polarCoord_symm, smul_eq_mul]
    _ = (∫ r in Ioi (0 : ℝ), 4 * r / (1 + r^2)^2) *
        ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
      rw [← setIntegral_prod_mul, MeasureTheory.Measure.volume_eq_prod]
      congr 1
      funext p
      rw [sq_abs]
      ring
    _ = 4 * Real.pi := by
      rw [hr]
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]
      rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring

/-- The total physical area of the original noncompact round stereographic chart. -/
theorem round_volume :
    riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ CurvedMapEnergy.roundMetric univ =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [CurvedMapEnergy.roundMetric, plane_volume_density, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  simp_rw [CurvedMapEnergy.exp_two_roundPotential]
  rw [← ofReal_integral_eq_lintegral_ofReal round_density_integrable
    (Filter.Eventually.of_forall (fun z => by positivity)), round_density_integral]

/-- Exact moving physical measure, derived from the actual conformal metric density. -/
theorem shrinking_volume_measure (t : ℝ) :
    riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (CurvedMapEnergy.shrinkingMetric t) =
      ENNReal.ofReal (CurvedMapEnergy.roundScale t) •
        riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ CurvedMapEnergy.roundMetric := by
  rw [CurvedMapEnergy.shrinkingMetric, CurvedMapEnergy.roundMetric,
    plane_volume_density, plane_volume_density]
  have he : (fun z => ENNReal.ofReal (Real.exp (2 * CurvedMapEnergy.shrinkingPotential t z))) =
      ENNReal.ofReal (CurvedMapEnergy.roundScale t) •
        (fun z => ENNReal.ofReal (Real.exp (2 * CurvedMapEnergy.roundPotential z))) := by
    funext z
    rw [CurvedMapEnergy.exp_two_shrinkingPotential,
      ENNReal.ofReal_mul (CurvedMapEnergy.roundScale_pos t).le]
    rfl
  rw [he, withDensity_smul' _ _ ENNReal.ofReal_ne_top]

/-- Total area follows the actual shrinking Ricci volume law on its original time interval. -/
theorem shrinking_volume (t : ℝ) (ht : t ∈ Ioo (-1 / 8 : ℝ) (1 / 8)) :
    riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (CurvedMapEnergy.shrinkingMetric t) univ =
      ENNReal.ofReal (4 * Real.pi * (1 - 2*t)) := by
  rw [shrinking_volume_measure, Measure.smul_apply, smul_eq_mul, round_volume,
    ← ENNReal.ofReal_mul (CurvedMapEnergy.roundScale_pos t).le,
    CurvedMapEnergy.roundScale_eq ht]
  congr 1
  ring

/-- The genuine branch map has globally bounded native energy, including the rank-loss point. -/
theorem square_energy_le (z : ℂ) :
    CurvedMapEnergy.energy (euclideanMetric (E := ℂ)) CurvedMapEnergy.roundMetric
      (fun w : ℂ => w^2) z ≤ 16 := by
  rw [CurvedMapEnergy.square_round_energy]
  have hq := Complex.normSq_nonneg z
  have hden : 0 < (1 + (Complex.normSq z)^2)^2 := by positivity
  apply (div_le_iff₀ hden).mpr
  have hq1 : Complex.normSq z ≤ 1 + (Complex.normSq z)^2 := by
    nlinarith [sq_nonneg (Complex.normSq z - 1)]
  have hq2 : 1 + (Complex.normSq z)^2 ≤ (1 + (Complex.normSq z)^2)^2 := by
    nlinarith [sq_nonneg (Complex.normSq z)]
  linarith

/-- Exact conformal pullback of the branch map in the original tangent spaces. -/
theorem square_pullback (z v : ℂ) :
    pullbackValue CurvedMapEnergy.roundMetric (fun w : ℂ => w^2) z v =
      CurvedMapEnergy.energy (euclideanMetric (E := ℂ)) CurvedMapEnergy.roundMetric
        (fun w : ℂ => w^2) z * (euclideanMetric (E := ℂ)).inner z v v := by
  have hp := CurvedMapEnergy.plane_map_pairing (fun _ : ℂ => 0)
    CurvedMapEnergy.roundPotential contDiff_const CurvedMapEnergy.roundPotential_smooth
    (fun w : ℂ => w^2) (differentiable_id.pow 2) z v v
  have he := CurvedMapEnergy.energy_plane (fun _ : ℂ => 0)
    CurvedMapEnergy.roundPotential contDiff_const CurvedMapEnergy.roundPotential_smooth
    (fun w : ℂ => w^2) (differentiable_id.pow 2) z
  rw [CurvedMapEnergy.planeMetric_zero] at hp he
  exact hp.trans (congrArg (· * (euclideanMetric (E := ℂ)).inner z v v) he.symm)

/-- The rank-losing square map supplies the actual static Euclidean-source flow data. -/
theorem square_flowData :
    FlowData (fun _ : ℝ => euclideanMetric (E := ℂ)) CurvedMapEnergy.roundMetric
      (fun z : ℂ => z^2) univ 0 1 (1/16) 0 0 (fun _ => 0)
      (fun _ => ComplexManifold.canonicalFundamentalForm (euclideanMetric (E := ℂ))) := by
  have hk : IsKahler (euclideanMetric (E := ℂ)) := by
    rw [← CurvedMapEnergy.planeMetric_zero]
    exact plane_isKahler _ _
  refine ⟨isOpen_univ, ⟨by norm_num, subset_univ _⟩, ⟨by norm_num, le_rfl, le_rfl⟩,
    ?_, fun _ _ => hk, plane_isKahler _ _, contMDiff_id.pow 2, ?_, contMDiffOn_const,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z i j
    exact (chartGramMatrix_entry_contMDiffOn (euclideanMetric (E := ℂ)) z i j).comp
      contMDiff_snd.contMDiffOn (fun _ hp => hp.2)
  · intro t ht z v w
    erw [CurvedMapEnergy.euclidean_plane_ricci]
    simpa using hasDerivAt_const t ((euclideanMetric (E := ℂ)).inner z v w)
  · intro t ht
    rw [← CurvedMapEnergy.planeMetric_zero]
    exact plane_fundamental_real11 _ _
  · intro t ht
    exact potential_zero _
  · intro t ht z v
    rw [ComplexManifold.canonicalFundamentalForm_apply _ hk.1, hk.1]
    change (1/16 : ℝ) * pullbackValue CurvedMapEnergy.roundMetric
      (fun w : ℂ => w^2) z (show ℂ from v) ≤ _
    rw [square_pullback]
    have hle := mul_le_mul_of_nonneg_right (square_energy_le z)
      (metric_inner_self_nonneg (euclideanMetric (E := ℂ)) z v)
    nlinarith
  · intro t ht x
    simp
  · intro t ht x
    simp

/-- The rank-loss map has strictly positive, finite physical mass on the actual disk. -/
theorem square_disk_mass :
    let h₀ := euclideanMetric (E := ℂ)
    let S := CurvedMapEnergy.energy h₀ CurvedMapEnergy.roundMetric (fun z : ℂ => z^2)
    let μ := riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ h₀
    let D := Metric.ball (0 : ℂ) 2
    μ D = ENNReal.ofReal (4 * Real.pi) ∧ IntegrableOn S D μ ∧
      0 < (∫ z in D, S z ∂μ) ∧ (∫ z in D, S z ∂μ) ≤ 64 * Real.pi := by
  dsimp only
  rw [riemannianVolumeMeasure_euclideanMetric]
  let S := CurvedMapEnergy.energy (euclideanMetric (E := ℂ)) CurvedMapEnergy.roundMetric
    (fun z : ℂ => z^2)
  let D := Metric.ball (0 : ℂ) 2
  have hv : volume D = ENNReal.ofReal (4 * Real.pi) := by
    dsimp [D]
    rw [Complex.volume_ball]
    norm_num [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ← NNReal.coe_real_pi]
  have hc : Continuous S :=
    (CurvedMapEnergy.energy_contMDiff _ _ _
      (contMDiff_real_of_complex (contMDiff_id.pow 2))).continuous
  have hn (z : ℂ) : 0 ≤ S z := CurvedMapEnergy.energy_nonneg _ _ _ _
  have hi16 : IntegrableOn (fun _ : ℂ => (16 : ℝ)) D volume := by
    exact integrableOn_const (by rw [hv]; exact ENNReal.ofReal_ne_top)
  have hi : IntegrableOn S D volume := hi16.mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hn z)] using square_energy_le z))
  refine ⟨hv, hi, ?_, ?_⟩
  · apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hn) hi).mpr
    apply (hc.isOpen_support.inter Metric.isOpen_ball).measure_pos volume
    refine ⟨1, ?_, ?_⟩
    · change S 1 ≠ 0
      exact (show S 1 = 4 from CurvedMapEnergy.square_round_energy_one).trans_ne (by norm_num)
    · norm_num [D, Metric.mem_ball, dist_eq_norm]
  · have he := integral_mono_ae hi hi16 (Filter.Eventually.of_forall square_energy_le)
    rw [setIntegral_const, Measure.real, hv, ENNReal.toReal_ofReal (by positivity)] at he
    simpa only [smul_eq_mul] using he.trans_eq (by ring)

/-- The exact cubic physical bound on the disk follows from volume and genuine trace mass. -/
theorem square_disk_cubic :
    let h₀ := euclideanMetric (E := ℂ)
    let Q := traceQ (fun _ => h₀) CurvedMapEnergy.roundMetric (fun z : ℂ => z^2)
      (fun _ => 0) 40 0
    let μ := riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ h₀
    let D := Metric.ball (0 : ℂ) 2
    IntegrableOn (fun z => Q 0 z^3) D μ ∧
      (∫ z in D, Q 0 z^3 ∂μ) ≤ 1648 * Real.pi := by
  let h₀ := euclideanMetric (E := ℂ)
  let D := Metric.ball (0 : ℂ) 2
  have hm := square_disk_mass
  have hfin : riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ h₀ D < ⊤ := by
    rw [hm.1]
    exact ENNReal.ofReal_lt_top
  have hv : (riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ h₀ D).toReal ≤ 4 * Real.pi := by
    rw [hm.1, ENNReal.toReal_ofReal (by positivity)]
  have h := momentContract h₀ CurvedMapEnergy.roundMetric (fun z : ℂ => z^2) D 0
    40 0 (4 * Real.pi) (64 * Real.pi) Metric.isOpen_ball.measurableSet
    (by norm_num) le_rfl (by positivity) (by positivity) (by simp)
    hfin hv hm.2.1 hm.2.2.2
  have hconst : momentConstant 40 0 (4 * Real.pi) (64 * Real.pi) = 1648 * Real.pi := by
    dsimp [momentConstant]
    ring
  rw [hconst] at h
  simpa [traceQ, h₀, D] using h

/-- The same shrinking round physical volume gives constant trace mass and the cubic bound. -/
theorem shrinking_mass (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 16)) :
    let g := CurvedMapEnergy.shrinkingMetric t
    let S := CurvedMapEnergy.energy g CurvedMapEnergy.roundMetric id
    let Q := traceQ CurvedMapEnergy.shrinkingMetric CurvedMapEnergy.roundMetric id
      (fun _ => 0) 4 0 t
    let μ := riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ g
    Integrable S μ ∧ (∫ z, S z ∂μ) = 4 * Real.pi ∧
      Integrable (fun z => Q z^3) μ ∧ (∫ z, Q z^3 ∂μ) ≤ 208 * Real.pi := by
  let g := CurvedMapEnergy.shrinkingMetric t
  let μ := riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ g
  have htime : t ∈ Ioo (-1/8 : ℝ) (1/8) := by
    constructor <;> linarith [ht.1, ht.2]
  have hv := shrinking_volume t htime
  let : IsFiniteMeasure μ := ⟨by rw [hv]; exact ENNReal.ofReal_lt_top⟩
  have hs : CurvedMapEnergy.energy g CurvedMapEnergy.roundMetric id =
      fun _ => (1 - 2*t)⁻¹ := by
    funext z
    rw [CurvedMapEnergy.shrinking_identity_energy, CurvedMapEnergy.roundScale_eq htime]
  have hi : Integrable (CurvedMapEnergy.energy g CurvedMapEnergy.roundMetric id) μ := by
    rw [hs]
    exact integrable_const _
  have hp : 0 < 1 - 2*t := by linarith [ht.2]
  have he : (∫ z, CurvedMapEnergy.energy g CurvedMapEnergy.roundMetric id z ∂μ) =
      4 * Real.pi := by
    rw [hs, integral_const, Measure.real, hv, ENNReal.toReal_ofReal (by positivity)]
    simp only [smul_eq_mul]
    field_simp
  have hvol : (μ univ).toReal ≤ 4 * Real.pi := by
    rw [hv, ENNReal.toReal_ofReal (by positivity)]
    nlinarith [Real.pi_pos, ht.1]
  have hm := momentContract g CurvedMapEnergy.roundMetric id univ 0 4 0
    (4 * Real.pi) (4 * Real.pi) MeasurableSet.univ (by norm_num) le_rfl
    (by positivity) (by positivity) (by simp) (measure_lt_top μ univ) hvol
    (by simpa using hi) (by simpa using he.le)
  refine ⟨hi, he, ?_⟩
  have hconst : momentConstant 4 0 (4 * Real.pi) (4 * Real.pi) = 208 * Real.pi := by
    dsimp [momentConstant]
    ring
  rw [hconst] at hm
  simpa [traceQ, g, μ] using hm

/-- The actual shrinking round family supplies every original nonzero geometric conclusion. -/
theorem shrinkingRoundConsumer : ShrinkingRoundConsumer := by
  have ht {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 16)) :
      t ∈ Ioo (-1/8 : ℝ) (1/8) := by
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨shrinking_flowData, CurvedMapEnergy.roundMetric_curvature_bound, ?_,
    by norm_num [eta], by norm_num [reactionConstant, eta],
    by norm_num [reactionRate, eta, Real.exp_neg, div_eq_mul_inv], ?_, ?_, ?_, ?_⟩
  · intro t htime z v
    refine ⟨?_, ?_⟩
    · have hh := metric_inner_self_nonneg CurvedMapEnergy.roundMetric z v
      erw [CurvedMapEnergy.shrinkingMetric_inner]
      rw [CurvedMapEnergy.roundScale_eq (ht htime)]
      nlinarith [htime.2]
    · simp only [pullbackValue, mfderiv_id, ContinuousLinearMap.id_apply]
      rfl
  · intro t htime z
    have heq : traceQ CurvedMapEnergy.shrinkingMetric CurvedMapEnergy.roundMetric id
        (fun _ => 0) 4 0 t z = Real.log (1 + (1 - 2*t)⁻¹) + 1 := by
      simp [traceQ, CurvedMapEnergy.shrinking_identity_energy,
        CurvedMapEnergy.roundScale_eq (ht htime)]
    have hp : 0 < 1 - 2*t := by linarith [htime.2]
    have hi : (1 - 2*t)⁻¹ ≤ (8/7 : ℝ) := by
      have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7 / 8)
        (show (7 / 8 : ℝ) ≤ 1 - 2*t by linarith [htime.2])
      norm_num at hh
      simpa only [one_div] using hh
    have hl := Real.log_le_log (show 0 < 1 + (1 - 2*t)⁻¹ by positivity)
      (show 1 + (1 - 2*t)⁻¹ ≤ 1 + (8/7 : ℝ) by linarith)
    refine ⟨heq, ?_, ?_, ?_⟩
    · rw [heq]
      have hh := Real.log_nonneg (show 1 ≤ 1 + (1 - 2*t)⁻¹ by linarith [inv_nonneg.mpr hp.le])
      linarith
    · rw [heq]
      linarith
    · have hb : (7/8 : ℝ) * CurvedMapEnergy.energy (CurvedMapEnergy.shrinkingMetric t)
          CurvedMapEnergy.roundMetric id z ≤ (Module.finrank ℂ ℂ : ℝ) := by
        rw [CurvedMapEnergy.shrinking_identity_energy, CurvedMapEnergy.roundScale_eq (ht htime)]
        norm_num
        nlinarith
      have hh := zeroPotential_reaction_le CurvedMapEnergy.shrinkingMetric
        CurvedMapEnergy.roundMetric id (Ioo (-1/8 : ℝ) (1/8)) 0 (1/16) (7/8)
        (fun t => ComplexManifold.canonicalFundamentalForm (CurvedMapEnergy.shrinkingMetric t))
        shrinking_flowData 1 CurvedMapEnergy.roundMetric_curvature_bound 4 (by norm_num)
        t htime z hb
      convert hh using 1
      norm_num [reactionConstant, reactionRate, eta, Real.exp_neg, div_eq_mul_inv]
  · intro t htime
    exact ⟨shrinking_volume t (ht htime), shrinking_mass t htime⟩
  · rw [CurvedMapEnergy.shrinking_identity_energy]
    norm_num [CurvedMapEnergy.roundScale]
  · have hh := CurvedMapEnergy.shrinkingMetric_evolution 0
      (show (0 : ℝ) ∈ Ioo (-1/8 : ℝ) (1/8) by constructor <;> norm_num) (0 : ℂ) (1 : ℂ) (1 : ℂ)
    have hd := hh.deriv
    erw [CurvedMapEnergy.shrinkingMetric_ricci, CurvedMapEnergy.roundMetric_inner] at hd
    norm_num at hd
    exact hd

/-- The genuine branch map retains rank loss, positive physical mass and the full reaction law. -/
theorem rankLossConsumer : RankLossConsumer := by
  refine ⟨square_flowData, CurvedMapEnergy.roundMetric_curvature_bound, Metric.isOpen_ball,
    by norm_num [Metric.mem_ball, dist_eq_norm],
    by norm_num [Metric.mem_ball, dist_eq_norm],
    (by
      intro z v
      erw [square_pullback]
      exact mul_le_mul_of_nonneg_right (square_energy_le z)
        (metric_inner_self_nonneg _ _ _)),
    CurvedMapEnergy.square_round_energy, ?_, ?_,
    CurvedMapEnergy.square_round_energy_zero, CurvedMapEnergy.square_round_energy_one,
    CurvedMapEnergy.square_round_jet_zero, CurvedMapEnergy.square_mfderiv_zero, ?_⟩
  · intro t ht z
    refine ⟨?_, ?_, ?_⟩
    · have hh := Real.log_nonneg (show 1 ≤ 1 + CurvedMapEnergy.energy
          (euclideanMetric (E := ℂ)) CurvedMapEnergy.roundMetric (fun z : ℂ => z^2) z by
          linarith [CurvedMapEnergy.energy_nonneg (euclideanMetric (E := ℂ))
            CurvedMapEnergy.roundMetric (fun z : ℂ => z^2) z])
      simpa [traceQ] using add_le_add_right hh 1
    · have hh := Real.log_le_log
        (show 0 < 1 + CurvedMapEnergy.energy (euclideanMetric (E := ℂ))
          CurvedMapEnergy.roundMetric (fun z : ℂ => z^2) z by
          linarith [CurvedMapEnergy.energy_nonneg (euclideanMetric (E := ℂ))
            CurvedMapEnergy.roundMetric (fun z : ℂ => z^2) z])
        (show 1 + CurvedMapEnergy.energy (euclideanMetric (E := ℂ))
          CurvedMapEnergy.roundMetric (fun z : ℂ => z^2) z ≤ 17 by linarith [square_energy_le z])
      simpa [traceQ] using add_le_add_right hh 1
    · have hb : (1/16 : ℝ) * CurvedMapEnergy.energy (euclideanMetric (E := ℂ))
          CurvedMapEnergy.roundMetric (fun z : ℂ => z^2) z ≤ (Module.finrank ℂ ℂ : ℝ) := by
        norm_num
        nlinarith [square_energy_le z]
      have hh := zeroPotential_reaction_le (fun _ => euclideanMetric (E := ℂ))
        CurvedMapEnergy.roundMetric (fun z : ℂ => z^2) univ 0 1 (1/16)
        (fun _ => ComplexManifold.canonicalFundamentalForm (euclideanMetric (E := ℂ)))
        square_flowData 1 CurvedMapEnergy.roundMetric_curvature_bound 40 (by norm_num) t ht z hb
      convert hh using 1
      norm_num [reactionConstant, reactionRate, eta, Real.exp_neg, div_eq_mul_inv]
  · exact ⟨square_disk_mass.1, square_disk_mass.2.1, square_disk_mass.2.2.1,
      square_disk_mass.2.2.2, square_disk_cubic⟩
  · simp only [traceQ, CurvedMapEnergy.square_round_energy_one,
      CurvedMapEnergy.square_round_energy_zero]
    norm_num
    exact Real.log_pos (by norm_num)

/-- The original inhabited rank-zero model has genuine unit physical volume. -/
theorem rankZero_volume :
    riemannianVolumeMeasure 𝓘(ℝ, Model 0) (Model 0)
      (euclideanMetric (E := Model 0)) univ = 1 := by
  let : MeasurableSpace (Model 0) := borel _
  let : BorelSpace (Model 0) := ⟨rfl⟩
  rw [riemannianVolumeMeasure_euclideanMetric]
  have hp : parallelepiped (stdOrthonormalBasis ℝ (Model 0)) = (univ : Set (Model 0)) := by
    apply Set.eq_univ_of_forall
    intro x
    rw [mem_parallelepiped_iff]
    refine ⟨0, ⟨le_rfl, ?_⟩, ?_⟩
    · exact fun _ => zero_le_one
    · exact Subsingleton.elim _ _
  rw [← hp]
  exact (stdOrthonormalBasis ℝ (Model 0)).volume_parallelepiped

/-- All original primitive flow inputs are produced on the inhabited rank-zero model. -/
theorem rankZero_flowData :
    FlowData (fun _ : ℝ => euclideanMetric (E := Model 0))
      (euclideanMetric (E := Model 0)) id univ 0 1 1 0 0
      (fun _ => 0) (fun _ => ComplexManifold.canonicalFundamentalForm
        (euclideanMetric (E := Model 0))) := by
  let h := euclideanMetric (E := Model 0)
  have hv (x : Model 0) (v : TangentSpace 𝓘(ℝ, Model 0) x) : v = 0 := by
    change (show Model 0 from v) = 0
    exact Subsingleton.elim _ _
  have hk : IsKahler h := ⟨CanonicalKahler.zero_dimension_consumer.2.1,
    CanonicalKahler.zero_dimension_consumer.2.2.2.1⟩
  refine ⟨isOpen_univ, ⟨by norm_num, subset_univ _⟩, ⟨by norm_num, le_rfl, le_rfl⟩,
    ?_, fun _ _ => hk, hk, contMDiff_id, ?_, contMDiffOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro z i j
    have hi := i.isLt
    have hz : Module.finrank ℝ (Model 0) = 0 := Module.finrank_zero_of_subsingleton
    omega
  · intro t ht x v w
    rw [hv x v, hv x w]
    simpa using hasDerivAt_const t (0 : ℝ)
  · intro t ht x v w
    have hform := CanonicalKahler.zero_dimension_consumer.2.2.1
    rw [hform]
    rfl
  · intro t ht
    exact potential_zero h
  · intro t ht x v
    rw [hv x v, CanonicalKahler.zero_dimension_consumer.2.2.1]
    simp [pullbackValue]
  · intro t ht x
    simp
  · intro t ht x
    simp

/-- The inhabited rank-zero case applies the actual moving-volume absorption theorem. -/
theorem rankZeroConsumer : RankZeroConsumer := by
  let h := euclideanMetric (E := Model 0)
  let g := fun _ : ℝ => h
  let μ := riemannianVolumeMeasure 𝓘(ℝ, Model 0) (Model 0) h
  have he (t : ℝ) (x : Model 0) : CurvedMapEnergy.energy (g t) h id x = 0 :=
    ((CurvedMapEnergy.degenerateConsumers 0 0 0).2.1 id x).1
  have hq (t : ℝ) (x : Model 0) : traceQ g h id (fun _ => 0) 1 0 t x = 1 := by
    simp [traceQ, he]
  have hv : μ univ = 1 := rankZero_volume
  let : IsFiniteMeasure μ := ⟨by rw [hv]; exact ENNReal.one_lt_top⟩
  have hproper (R : ℝ) : IsCompact {_x : Model 0 | (1 : ℝ) ≤ R} :=
    (Set.toFinite _).isCompact
  have henergy : (∫⁻ _t in Icc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal
      (h.inner x (gradFun h (fun _ => 1) x) (gradFun h (fun _ => 1) x)) ∂μ) = 0 := by
    have hz (x : Model 0) : gradFun h (fun _ => 1) x = 0 := by
      change (show Model 0 from gradFun h (fun _ => 1) x) = 0
      exact Subsingleton.elim _ _
    simp_rw [hz]
    simp
  let Q : ℝ → C^∞⟮𝓘(ℝ, Model 0), Model 0; ℝ⟯ := fun _ => ContMDiffMap.const 1
  have hrate : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      (1 / 2 : ℝ) * traceTimeDerivMetric 𝓘(ℝ, Model 0) g t x ≤ 0 := by
    intro t ht x
    simp [traceTimeDerivMetric, g, Matrix.mul_apply, Matrix.trace]
  have hPDE : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      deriv (fun r => Q r x) t - ΔG (g t) (Q t) x ≤ 1 - Real.exp (-1) * Real.exp (Q t x) := by
    intro t ht x
    change deriv (fun _ : ℝ => (1 : ℝ)) t - ΔG (g t) (ContMDiffMap.const 1) x ≤
      1 - Real.exp (-1) * Real.exp 1
    rw [Δ_g_const]
    simp [← Real.exp_add]
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x => Q t x ^ 3) μ ∧
      (∫ x, Q t x ^ 3 ∂μ) ≤ 1 := by
    intro t ht
    constructor
    · change Integrable (fun _ : Model 0 => (1 : ℝ)^3) μ
      exact integrable_const _
    · change (∫ _x : Model 0, (1 : ℝ)^3 ∂μ) ≤ 1
      simp [integral_const, Measure.real, hv]
  have hK : max (Real.exp 1 * (1 - 0)) ((1 + 1 * (1 - 0)) / Real.exp (-1)) ≤
      2 * Real.exp 1 := by
    rw [max_le_iff]
    constructor
    · nlinarith [Real.exp_pos 1]
    · norm_num [Real.exp_neg]
  have hb := Analysis.Parabolic.removableEnd_exponential_absorption g univ isOpen_univ
    rankZero_flowData.metricSmooth 0 1 0 1 1 (Real.exp (-1)) 1 (2 * Real.exp 1)
    (by norm_num) (subset_univ _) zero_le_one zero_le_one (Real.exp_pos _) hrate
    (fun _ => 1) contMDiff_const (fun _ => le_rfl) hproper
    (by rw [henergy]; exact ENNReal.zero_lt_top) Q contMDiffOn_const
    (by intro t ht x; change (1 : ℝ) ≤ 1 ∧ 1 ≤ 1 * 1; norm_num) hPDE hM hK
  refine ⟨⟨0⟩, rankZero_flowData, ?_, fun t x => ⟨he t x, hq t x⟩,
    hv, hproper, henergy, ?_⟩
  · refine ⟨le_rfl, ?_⟩
    intro x v w
    have hz : DifferentialGeometry.Geometry.Curvature.riemannOp (LeviCivita h) x v w w = 0 := by
      change (show Model 0 from
        DifferentialGeometry.Geometry.Curvature.riemannOp (LeviCivita h) x v w w) = 0
      exact Subsingleton.elim _ _
    rw [hz]
    simp only [map_zero, zero_apply, zero_mul, le_refl]
  · intro t ht x
    rw [hq]
    have hh := hb t ht x
    change (1 : ℝ) ≤ Real.log ((2 * Real.exp 1) / (t - 0)) at hh
    simpa only [sub_zero] using hh

/-- The empty-open consumer keeps the original physical measure and integral. -/
theorem emptyConsumer : EmptyConsumer := by
  refine ⟨⟨fun x => x.2⟩, ?_, ?_, ?_⟩
  · exact measure_empty
  · simp
  · intro t ht x
    exact False.elim x.2

/-- The genuine quadratic potential has the normalized exterior form and physical Laplacian. -/
theorem nonconstantPotentialConsumer : NonconstantPotentialConsumer := by
  exact CanonicalKahlerPotential.nonconstantPotentialConsumer

/-- Fixed background forms are a literal specialization of the time-dependent geometric data. -/
theorem fixedAlphaConsumer : FixedAlphaConsumer.{uE, uM} := by
  exact CanonicalKahlerPotential.fixedAlphaConsumer

/-- The complete conjunction of all six genuine consumer contracts. -/
def ConsumerContract : Prop :=
  ShrinkingRoundConsumer ∧ RankLossConsumer ∧ NonconstantPotentialConsumer ∧
  FixedAlphaConsumer.{uE,uM} ∧ RankZeroConsumer ∧ EmptyConsumer

/-- Literal full family, with independent source/target model/manifold universes. -/
def FullContract : Prop :=
  GeometricFamily.{uE,uF,uM,uN} ∧ ConsumerContract.{uE,uM}
/-- All six actual consumers, including nonconstant potential, rank loss and both degeneracies. -/
theorem consumerContract : ConsumerContract.{uE, uM} :=
  ⟨shrinkingRoundConsumer, rankLossConsumer, nonconstantPotentialConsumer,
    fixedAlphaConsumer, rankZeroConsumer, emptyConsumer⟩

/-- The entire original eight-producer and six-consumer family. -/
theorem fullContract : FullContract.{uE, uF, uM, uN} :=
  ⟨geometricFamily, consumerContract⟩

end DifferentialGeometry.ComplexDifferential.SchwarzPotential
