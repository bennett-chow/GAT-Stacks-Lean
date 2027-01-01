/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
import RicciFlow.Geometry.Operator.ScalarLaplacianChain

/-! # Retaining both endpoints in the moving heat-row identity -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

/-- Both endpoints use the actual probability row and moving volume. The
time parameter is lag from c. No integrability of the action is an input. -/
def rowDissipationIdentity {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k Q : ℝ → C^∞⟮I, M; ℝ⟯) (W : ℝ → M → ℝ) (c T : ℝ) : Prop :=
  let g := fun r => S.family.metric (c - r)
  let μ := fun r => riemannianVolumeMeasure I M (g r)
  let ρ := fun r => k (c - r)
  let A := fun r x => ρ r x * W (c - r) x
  let E := fun r => ∫ x, ρ r x * Q (c - r) x ∂μ r
  (∀ r ∈ Icc 0 T, Integrable (fun x => ρ r x * Q (c - r) x) (μ r)) ∧
  (∀ᵐ r ∂timeMeasure T, Integrable (A r) (μ r)) ∧
  Integrable (fun r => ∫ x, A r x ∂μ r) (timeMeasure T) ∧
  2 * (∫ r, ∫ x, A r x ∂μ r ∂timeMeasure T) = E T - E 0

/-- Bounded scalar observables with nonnegative dissipation and a gradient bound. -/
def nativeRowDissipationContract {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  IsSolutionOn S →
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
  (∀ t ∈ D.regular, ∀ x, 0 < k t x) →
  (∀ t ∈ D.regular, ∀ x,
    HasDerivAt (fun s => k s x)
      (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t) →
  ∀ c T K B : ℝ, 0 < T → (∀ r ∈ Icc 0 T, c - r ∈ D.regular) →
    rowSlabBounds S k c T K B →
    ∀ (Q : ℝ → C^∞⟮I, M; ℝ⟯) (W : ℝ → M → ℝ) (L : ℝ), 0 ≤ L →
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    ContinuousOn (fun p : ℝ × M => W p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => Q s x)
      (ΔG (S.family.metric t) (Q t) x - 2 * W t x) t) →
    (∀ r ∈ Icc 0 T, ∀ x,
      let t := c - r
      let g := S.family.metric t
      0 ≤ W t x ∧ |Q t x| ≤ L ∧
        g.inner x (gradFun g (Q t) x) (gradFun g (Q t) x) ≤ L * W t x) →
    rowDissipationIdentity S k Q W c T

/-- Exact variance of a bounded forward scalar heat solution on the same row. -/
def nativeScalarRowVarianceContract {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  IsSolutionOn S →
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
  (∀ t ∈ D.regular, ∀ x, 0 < k t x) →
  (∀ t ∈ D.regular, ∀ x,
    HasDerivAt (fun s => k s x)
      (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t) →
  ∀ c T K B : ℝ, 0 < T → (∀ r ∈ Icc 0 T, c - r ∈ D.regular) →
    rowSlabBounds S k c T K B →
    ∀ (u : ℝ → C^∞⟮I, M; ℝ⟯) (R : ℝ),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
    (∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric t) (u t) x) t) →
    (∀ r ∈ Icc 0 T, ∀ x, |u (c - r) x| ≤ R) →
    let W := fun t x => (S.family.metric t).inner x (gradFun (S.family.metric t) (u t) x)
      (gradFun (S.family.metric t) (u t) x)
    rowDissipationIdentity S k (fun t => (u t) * (u t)) W c T

open DifferentialGeometry.Analysis
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private pointwise_quadratic from RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit
open private cutoff_integrable compact_ftc exhaustion from
  RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

private def cutValue (ρ Q χ : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  χ x ^ 2 * (ρ x * Q x)

private def cutRate (g : SmoothRiemannianMetric I M) (ρ Q χ : C^∞⟮I, M; ℝ⟯)
    (W : M → ℝ) (x : M) : ℝ :=
  χ x ^ 2 * (Q x * ΔG g ρ x - ρ x * ΔG g Q x + 2 * (ρ x * W x))

private def test (χ Q : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => χ x * χ x * Q x, (χ.contMDiff.mul χ.contMDiff).mul Q.contMDiff⟩

private def mixed (g : SmoothRiemannianMetric I M) (ρ Q χ : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  g.inner x (gradFun g ρ x) (gradFun g (test χ Q) x)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma mixed_formula (g : SmoothRiemannianMetric I M) (ρ Q χ : C^∞⟮I, M; ℝ⟯) (x : M) :
    mixed g ρ Q χ x = χ x ^ 2 * g.inner x (gradFun g ρ x) (gradFun g Q x) +
      2 * χ x * Q x * g.inner x (gradFun g ρ x) (gradFun g χ x) := by
  have hc := χ.contMDiff.mdifferentiable (by simp) x
  have hc' : MDifferentiableAt I 𝓘(ℝ) (fun y => χ y * χ y) x := hc.mul hc
  change g.inner x (gradFun g ρ x) (gradFun g (fun y => χ y * χ y * Q y) x) = _
  rw [Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hc'
    (Q.contMDiff.mdifferentiable (by simp) x),
    Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hc hc]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma flux_quadratic (g : SmoothRiemannianMetric I M)
    (ρ Q χ : C^∞⟮I, M; ℝ⟯) (W : M → ℝ) (x : M) (r K L : ℝ)
    (hp : 0 < ρ x) (hk : ρ x ≤ K) (hb : |Q x| ≤ L)
    (hg : g.inner x (gradFun g Q x) (gradFun g Q x) ≤ L * W x) :
    0 ≤ (L * (χ x ^ 2 * (ρ x * W x)) + χ x ^ 2 * rowFisherDensity g ρ x) * (r * r) +
      (mixed g Q ρ χ x - mixed g ρ Q χ x) * (2 * r) +
      4 * (1 + L ^ 2) * K * g.inner x (gradFun g χ x) (gradFun g χ x) := by
  rw [mixed_formula, mixed_formula, g.symm x (gradFun g ρ x) (gradFun g Q x)]
  let v := gradFun g χ x
  let a := gradFun g Q x
  let b := gradFun g ρ x
  have h₁ := pointwise_quadratic g x a ((2 : ℝ) • v) (ρ x) (χ x * r) hp
  have h₂ := pointwise_quadratic g x b ((-2 * Q x * ρ x) • v) (ρ x)⁻¹
    (χ x * r) (inv_pos.mpr hp)
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg hp.le) (sq_nonneg (χ x * r))
  have h₄ : ρ x * (1 + Q x ^ 2) ≤ K * (1 + L ^ 2) := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at he
    exact mul_le_mul hk (add_le_add_right he _) (by positivity) (hp.le.trans hk)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (metric_inner_self_nonneg g x v)
  simp only [map_smul, smul_apply, smul_eq_mul, rowFisherDensity, a, b, v] at h₁ h₂ h₅ ⊢
  field_simp at h₂ ⊢
  linarith only [h₂, mul_nonneg hp.le h₁, mul_le_mul_of_nonneg_left h₃ hp.le,
    mul_le_mul_of_nonneg_left h₅ hp.le]

omit [I.Boundaryless] in
private lemma compact_weight (g : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)
    (hs : HasCompactSupport χ) {f : M → ℝ} (hf : Continuous f) :
    Integrable (fun x => χ x ^ 2 * f x) (riemannianVolumeMeasure I M g) := by
  have hsq : HasCompactSupport (fun x => χ x ^ 2) := by
    simp only [sq]
    exact hs.mul_right
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    ((χ.contMDiff.continuous.pow 2).mul hf) hsq.mul_right

private lemma spatial_quadratic (g : SmoothRiemannianMetric I M)
    (ρ Q χ : C^∞⟮I, M; ℝ⟯) (W : M → ℝ) (r K L a : ℝ)
    (hs : HasCompactSupport χ) (hw : Continuous W)
    (hp : ∀ x, 0 < ρ x) (hk : ∀ x, ρ x ≤ K) (hb : ∀ x, |Q x| ≤ L)
    (hg : ∀ x, g.inner x (gradFun g Q x) (gradFun g Q x) ≤ L * W x)
    (ha : (∫ x, g.inner x (gradFun g χ x) (gradFun g χ x)
      ∂riemannianVolumeMeasure I M g) ≤ a) (hK : 0 ≤ K) :
    let μ := riemannianVolumeMeasure I M g
    let A := ∫ x, χ x ^ 2 * (ρ x * W x) ∂μ
    let F := ∫ x, χ x ^ 2 * rowFisherDensity g ρ x ∂μ
    let D := ∫ x, cutRate g ρ Q χ W x ∂μ
    0 ≤ (L * A + F) * (r * r) + (D - 2 * A) * (2 * r) + 4 * (1 + L ^ 2) * K * a := by
  intro μ A F D
  let e := fun x => g.inner x (gradFun g χ x) (gradFun g χ x)
  let Iw := fun x => χ x ^ 2 * (ρ x * W x)
  let If := fun x => χ x ^ 2 * rowFisherDensity g ρ x
  let P := fun (u v : C^∞⟮I, M; ℝ⟯) x => test χ v x * ΔG g u x
  have hs' (v : C^∞⟮I, M; ℝ⟯) : HasCompactSupport (test χ v) :=
    (hs.mul_right (f' := (χ : M → ℝ))).mul_right
  have green (u v : C^∞⟮I, M; ℝ⟯) :
      Integrable (mixed g u v χ) μ ∧ Integrable (P u v) μ ∧
        (∫ x, mixed g u v χ x ∂μ) = -(∫ x, P u v x ∂μ) :=
    compact_scalar_green g (gradG g u) _ (hs' v)
  obtain ⟨hm, hp₁, he₁⟩ := green Q ρ
  obtain ⟨hn, hp₂, he₂⟩ := green ρ Q
  have hi : Integrable Iw μ := compact_weight g χ hs (ρ.contMDiff.continuous.mul hw)
  have hf : Integrable If μ := compact_weight g χ hs
    ((ρ.contMDiff.continuous.inv₀ (fun x => (hp x).ne')).mul
      (contMDiff_g_inner_of_smooth_sections g (gradG g ρ) (gradG g ρ)).continuous)
  have he : Integrable e μ := cutoff_integrable g χ hs
  have hd : D = (∫ x, P ρ Q x ∂μ) - (∫ x, P Q ρ x ∂μ) + 2 * A := by
    have hP : Integrable (fun x => P ρ Q x - P Q ρ x) μ := hp₂.sub hp₁
    change (∫ x, cutRate g ρ Q χ W x ∂μ) = _ - _ + 2 * (∫ x, Iw x ∂μ)
    rw [← integral_sub hp₂ hp₁, ← integral_const_mul,
      ← integral_add hP (hi.const_mul 2)]
    apply integral_congr_ae
    filter_upwards [] with x
    change χ x ^ 2 * (Q x * ΔG g ρ x - ρ x * ΔG g Q x + 2 * (ρ x * W x)) =
      χ x * χ x * Q x * ΔG g ρ x - χ x * χ x * ρ x * ΔG g Q x + 2 * (χ x ^ 2 * (ρ x * W x))
    ring
  let C := 4 * (1 + L ^ 2) * K
  have hsum : 0 ≤ ∫ x, (L * Iw x + If x) * (r * r) +
      (mixed g Q ρ χ x - mixed g ρ Q χ x) * (2 * r) + C * e x ∂μ :=
    integral_nonneg fun x => flux_quadratic g ρ Q χ W x r K L (hp x) (hk x) (hb x) (hg x)
  have h₁ := ((hi.const_mul L).add hf).mul_const (r * r)
  have h₂ := (hm.sub hn).mul_const (2 * r)
  simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂
  have hi₁ : Integrable (fun x => (L * Iw x + If x) * (r * r) +
      (mixed g Q ρ χ x - mixed g ρ Q χ x) * (2 * r)) μ := h₁.add h₂
  rw [integral_add hi₁ (he.const_mul C), integral_add h₁ h₂, integral_mul_const,
    integral_mul_const, integral_const_mul, integral_add (hi.const_mul L) hf, integral_const_mul,
    integral_sub hm hn, he₁, he₂] at hsum
  have hc : (∫ x, e x ∂μ) ≤ a := ha
  change 0 ≤ (L * A + F) * (r * r) + (D - 2 * A) * (2 * r) + C * a
  change 0 ≤ (L * A + F) * (r * r) +
    (-(∫ x, P Q ρ x ∂μ) - -(∫ x, P ρ Q x ∂μ)) * (2 * r) + C * (∫ x, e x ∂μ) at hsum
  rw [hd]
  linarith only [hsum, mul_le_mul_of_nonneg_left hc (show 0 ≤ C by unfold C; positivity)]

private lemma moving_rate {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (q : SmoothRiemannianMetric I M)
    (k u : ℝ → C^∞⟮I, M; ℝ⟯) (W : ℝ → M → ℝ)
    (χ : C^∞⟮I, M; ℝ⟯) (c r : ℝ) (ht : c - r ∈ D.regular)
    (x : M) (hu : HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric (c - r)) (u (c - r)) x - 2 * W (c - r) x) (c - r))
    (hk : HasDerivAt (fun t => k t x)
      (-ΔG (S.family.metric (c - r)) (k (c - r)) x +
        metricScalarAt (S.family.metric (c - r)) x * k (c - r) x) (c - r)) :
    let g := fun s => S.family.metric (c - s)
    HasDerivAt (fun s => riemannianVolumeDensity q (g s) x * cutValue (k (c - s)) (u (c - s)) χ x)
      (riemannianVolumeDensity q (g r) x *
    cutRate (g r) (k (c - r)) (u (c - r)) χ (W (c - r)) x) r := by
  intro g
  have hv := hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q ht x
  have h := (hv.mul ((hk.mul hu).const_mul (χ x ^ 2))).scomp r
    ((hasDerivAt_const r c).sub (hasDerivAt_id r))
  convert h using 1
  · rfl
  dsimp only [cutRate, g, SolutionOn.scalar, SolutionFamily.scalar]
  simp only [SolutionOn.family_metric, zero_sub, neg_smul, one_smul, Pi.mul_apply]
  ring

private lemma compact_rate {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (u : ℝ → C^∞⟮I, M; ℝ⟯) (W : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric t) (u t) x - 2 * W t x) t)
    (hh : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ r ∈ Icc 0 T, c - r ∈ D.regular)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let g := fun r => S.family.metric (c - r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    let A := fun r => ∫ x, cutRate (g r) (k (c - r)) (u (c - r)) χ (W (c - r)) x ∂μ r
    Integrable A (timeMeasure T) ∧
      (∫ r, A r ∂timeMeasure T) = (∫ x, cutValue (k (c - T)) (u (c - T)) χ x ∂μ T) -
        ∫ x, cutValue (k (c - 0)) (u (c - 0)) χ x ∂μ 0 := by
  intro g μ A
  let q := S.family.metric c
  let ν := riemannianVolumeMeasure I M q
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let J := {r | c - r ∈ D.regular}
  have hJ : IsOpen J := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hm : Set.MapsTo (fun p : ℝ × M => (c - p.1, p.2)) (J ×ˢ (univ : Set M))
      (D.regular ×ˢ (univ : Set M)) := fun p ht => ⟨ht.1, mem_univ _⟩
  let F := fun r x => riemannianVolumeDensity q (g r) x * cutValue (k (c - r)) (u (c - r)) χ x
  let Q := fun r x => riemannianVolumeDensity q (g r) x *
    cutRate (g r) (k (c - r)) (u (c - r)) χ (W (c - r)) x
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (J ×ˢ (univ : Set M)) := by
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
    let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
    have hv := (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
      (G := S.family) hS.smoothMetric q).comp hrev.contMDiffOn hm
    have hκ := hk.comp hrev.contMDiffOn hm
    have hχ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => χ p.2) (J ×ˢ (univ : Set M)) :=
      (χ.contMDiff.comp contMDiff_snd).contMDiffOn
    have hu' := hu.comp hrev.contMDiffOn hm
    simp only [F, cutValue, sq]
    exact hv.mul ((hχ.mul hχ).mul (hκ.mul hu'))
  have ht := compact_ftc (μ := ν) hJ F Q (K := tsupport χ) hs hf
    (fun r x _ hx => by simp [F, cutValue, image_eq_zero_of_notMem_tsupport hx])
    (fun r x _ hx => by simp [Q, cutRate, image_eq_zero_of_notMem_tsupport hx])
    (fun r hr x => moving_rate S hS q k u W χ c r hr x (hd _ hr x) (hh _ hr x))
    hT (fun r hr => hreg r hr)
  have he (r : ℝ) : A r = ∫ x, Q r x ∂ν :=
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r) _
  have he' (r : ℝ) : (∫ x, cutValue (k (c - r)) (u (c - r)) χ x ∂μ r) = ∫ x, F r x ∂ν :=
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r) _
  rw [funext he, he', he']
  exact ht

private lemma time_quadratic {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {A F R : Y → ℝ} (hA : Integrable A ν) (hF : Integrable F ν) (hR : Integrable R ν)
    {L C : ℝ} (h : ∀ r : ℝ, ∀ᵐ t ∂ν,
      0 ≤ (L * A t + F t) * (r * r) + (R t - 2 * A t) * (2 * r) + C) :
    ((∫ t, R t ∂ν) - 2 * (∫ t, A t ∂ν)) ^ 2 ≤
      (L * (∫ t, A t ∂ν) + ∫ t, F t ∂ν) * (ν.real univ * C) := by
  have hq (r : ℝ) : 0 ≤ (L * (∫ t, A t ∂ν) + ∫ t, F t ∂ν) * (r * r) +
      (2 * ((∫ t, R t ∂ν) - 2 * (∫ t, A t ∂ν))) * r + ν.real univ * C := by
    have hu := integral_nonneg_of_ae (h r)
    have h₁ := ((hA.const_mul L).add hF).mul_const (r * r)
    have h₂ := (hR.sub (hA.const_mul 2)).mul_const (2 * r)
    simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂
    have hi : Integrable (fun t => (L * A t + F t) * (r * r) +
        (R t - 2 * A t) * (2 * r)) ν := h₁.add h₂
    rw [integral_add hi (integrable_const C), integral_add h₁ h₂, integral_mul_const,
      integral_mul_const, integral_add (hA.const_mul L) hF, integral_const_mul,
      integral_sub hR (hA.const_mul 2), integral_const_mul, integral_const, smul_eq_mul] at hu
    linarith only [hu]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

private lemma balance_limit {A D b : ℕ → ℝ} {L F d : ℝ}
    (hd : Tendsto D atTop (𝓝 d)) (hb : Tendsto b atTop (𝓝 0))
    (he : ∀ j, (D j - 2 * A j) ^ 2 ≤ (L * A j + F) * b j) :
    Tendsto A atTop (𝓝 (d / 2)) := by
  have hs : Tendsto (fun j => (D j - 2 * A j) ^ 2) atTop (𝓝 0) := by
    have hl := (((hd.const_mul L).add_const (2 * F)).mul hb).add
      (((hb.const_mul L).pow 2).div_const 4)
    simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun j => sq_nonneg _) (fun j => ?_)
    linarith only [he j, sq_nonneg (D j - 2 * A j + L * b j / 2)]
  have ha := hs.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at ha
  have hz : Tendsto (fun j => D j - 2 * A j) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using ha.neg) ha
      (fun _ => neg_abs_le _) (fun _ => le_abs_self _)
  have ht := (hd.sub hz).div_const 2
  simpa only [sub_zero, sub_sub_cancel, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    using ht

private lemma integrate_exhaustion {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (μ : Y → Measure X) (F : Y → X → ℝ) (η : ℕ → X → ℝ)
    (hh : ∀ j x, η j x ∈ Icc 0 1)
    (ht : ∀ x, Tendsto (fun j => η j x) atTop (𝓝 1))
    (hf : ∀ᵐ y ∂ν, Measurable (F y) ∧ (∀ x, 0 ≤ F y x) ∧
      ∀ j, Integrable (fun x => η j x * F y x) (μ y))
    {b : ℝ} (hi : ∀ j, Integrable (fun y => ∫ x, η j x * F y x ∂μ y) ν)
    (hl : Tendsto (fun j => ∫ y, ∫ x, η j x * F y x ∂μ y ∂ν) atTop (𝓝 b)) :
    let A := fun y => ∫ x, F y x ∂μ y
    (∀ᵐ y ∂ν, Integrable (F y) (μ y)) ∧ Integrable A ν ∧ (∫ y, A y ∂ν) = b := by
  intro A
  obtain ⟨hs, ha, _⟩ := exhaustion ν μ F η hh ht hf hl (fun j => ⟨hi j, le_rfl⟩)
  refine ⟨hs, ha, tendsto_nhds_unique ?_ hl⟩
  refine tendsto_integral_of_dominated_convergence A
    (fun j => (hi j).aestronglyMeasurable) ha ?_ ?_
  · intro j
    filter_upwards [hf, hs] with y hy h
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg
      (fun x => mul_nonneg (hh j x).1 (hy.2.1 x)))]
    exact integral_mono (hy.2.2 j) h fun x => mul_le_of_le_one_left (hy.2.1 x) (hh j x).2
  filter_upwards [hf, hs] with y hy h
  refine tendsto_integral_of_dominated_convergence (F y)
    (fun j => (hy.2.2 j).aestronglyMeasurable) h ?_ ?_
  · intro j
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh j x).1 (hy.2.1 x))]
    exact mul_le_of_le_one_left (hy.2.1 x) (hh j x).2
  filter_upwards [] with x
  simpa only [one_mul] using (ht x).mul_const (F y x)

omit [I.Boundaryless] in
private lemma action_time {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (W : ℝ → M → ℝ)
    (hw : ContinuousOn (fun p : ℝ × M => W p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    {c T : ℝ} (hreg : ∀ r ∈ Icc 0 T, c - r ∈ D.regular)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let g := fun r => S.family.metric (c - r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    Integrable (fun r => ∫ x, χ x ^ 2 * W (c - r) x ∂μ r)
      (timeMeasure T) := by
  intro g μ
  let f := fun s x => χ x ^ 2 * W s x
  have hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (D.regular ×ˢ (univ : Set M)) := by
    have hχ : Continuous (fun p : ℝ × M => χ p.2) := χ.contMDiff.continuous.comp continuous_snd
    exact (hχ.pow 2).continuousOn.mul hw
  have he := continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
    (fun α i j => (hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) Subset.rfl α i j).continuousOn) f hf (K := tsupport χ) hs
    (fun t _ x hx => by simp [f, image_eq_zero_of_notMem_tsupport hx])
  exact (he.comp (continuous_const.sub continuous_id).continuousOn hreg).integrableOn_Icc

private lemma localized_balance {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (u : ℝ → C^∞⟮I, M; ℝ⟯) (W : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hd : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun s => u s x)
      (ΔG (S.family.metric t) (u t) x - 2 * W t x) t)
    (hh : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ r ∈ Icc 0 T, c - r ∈ D.regular)
    (hp : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hw : ContinuousOn (fun p : ℝ × M => W p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (hv : ∀ x, χ x ∈ Icc 0 1)
    {K L a B : ℝ} (hK : 0 ≤ K) (hf : rowFisherEstimate S k c T B)
    (hb : ∀ t ∈ Icc 0 T,
      let g := S.family.metric (c - t)
      let Q := u (c - t)
      (∀ x, k (c - t) x ≤ K ∧ |Q x| ≤ L ∧
        g.inner x (gradFun g Q x) (gradFun g Q x) ≤ L * W (c - t) x) ∧
      (∫ x, g.inner x (gradFun g χ x) (gradFun g χ x)
        ∂riemannianVolumeMeasure I M g) ≤ a) :
    let g := fun r => S.family.metric (c - r)
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    let ρ := fun r => k (c - r)
    let H := fun r => ∫ x, cutValue (ρ r) (u (c - r)) χ x ∂μ r
    let A := fun r => ∫ x, χ x ^ 2 * (ρ r x * W (c - r) x) ∂μ r
    let F := fun r => ∫ x, rowFisherDensity (g r) (ρ r) x ∂μ r
    Integrable A (timeMeasure T) ∧
      (H T - H 0 - 2 * (∫ r, A r ∂timeMeasure T)) ^ 2 ≤
        (L * (∫ r, A r ∂timeMeasure T) + ∫ r, F r ∂timeMeasure T) *
          (T * (4 * (1 + L ^ 2) * K * a)) := by
  intro g μ ρ H A F
  have hA : Integrable A (timeMeasure T) :=
    action_time S hS (fun t x => k t x * W t x) (hk.continuousOn.mul hw) hreg χ hs
  let R := fun r => ∫ x, cutRate (g r) (ρ r) (u (c - r)) χ (W (c - r)) x ∂μ r
  obtain ⟨hi, he⟩ : Integrable R (timeMeasure T) ∧
      (∫ r, R r ∂timeMeasure T) = H T - H 0 :=
    compact_rate S hS k hk u W hu hd hh hT hreg χ hs
  let C := 4 * (1 + L ^ 2) * K * a
  have hF : Integrable F (timeMeasure T) := hf.2.2.1
  have hfi : ∀ᵐ t ∂timeMeasure T, Integrable (rowFisherDensity (g t) (ρ t)) (μ t) := hf.2.1
  have hq (r : ℝ) : ∀ᵐ t ∂timeMeasure T,
      0 ≤ (L * A t + F t) * (r * r) + (R t - 2 * A t) * (2 * r) + C := by
    filter_upwards [hfi, ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
      with t hft ht
    have hpos := hp _ (hreg t ht)
    have hwt : Continuous (W (c - t)) := continuousOn_univ.mp
      (hw.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hreg t ht, mem_univ _⟩))
    obtain ⟨htb, ha⟩ := hb t ht
    have h := spatial_quadratic (g t) (ρ t) (u (c - t)) χ (W (c - t)) r K L a
      hs hwt hpos (fun x => (htb x).1) (fun x => (htb x).2.1) (fun x => (htb x).2.2) ha hK
    let f := rowFisherDensity (g t) (ρ t)
    have hc : Continuous f :=
      ((ρ t).contMDiff.continuous.inv₀ (fun x => (hpos x).ne')).mul
        (contMDiff_g_inner_of_smooth_sections (g t) (gradG (g t) (ρ t))
          (gradG (g t) (ρ t))).continuous
    have hcut : (∫ x, χ x ^ 2 * f x ∂μ t) ≤ F t := by
      apply integral_mono (compact_weight (g t) χ hs hc) hft
      intro x
      have hn : 0 ≤ f x := mul_nonneg (inv_nonneg.mpr (hpos x).le)
        (metric_inner_self_nonneg (g t) x _)
      exact mul_le_of_le_one_left hn (by nlinarith [(hv x).1, (hv x).2])
    exact h.trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right
      (add_le_add_right hcut _) (mul_self_nonneg r)) _) _)
  have h := time_quadratic hA hF hi hq
  rw [he, timeMeasure_real_univ hT.le] at h
  exact ⟨hA, h⟩

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M] in
private lemma endpoint {μ : Measure M} (ρ Q : C^∞⟮I, M; ℝ⟯) {L : ℝ}
    (hρ : Integrable ρ μ) (hQ : ∀ x, |Q x| ≤ L) (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hh : ∀ j x, χ j x ∈ Icc 0 1) (ht : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) :
    Integrable (fun x => ρ x * Q x) μ ∧
    Tendsto (fun j => ∫ x, cutValue ρ Q (χ j) x ∂μ) atTop (𝓝 (∫ x, ρ x * Q x ∂μ)) := by
  have hi : Integrable (fun x => ρ x * Q x) μ := by
    apply (hρ.norm.mul_const L).mono'
      (ρ.contMDiff.continuous.mul Q.contMDiff.continuous).aestronglyMeasurable
    filter_upwards [] with x
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (Q x)]
    exact mul_le_mul_of_nonneg_left (hQ x) (norm_nonneg _)
  refine ⟨hi, tendsto_integral_of_dominated_convergence _ ?_ hi.norm ?_ ?_⟩
  · exact fun j => (((χ j).contMDiff.continuous.pow 2).mul
      (ρ.contMDiff.continuous.mul Q.contMDiff.continuous)).aestronglyMeasurable
  · intro j
    filter_upwards [] with x
    rw [cutValue, norm_mul, Real.norm_eq_abs (χ j x ^ 2), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [(hh j x).1, (hh j x).2])
  filter_upwards [] with x
  simpa only [cutValue, one_pow, one_mul] using ((ht x).pow 2).mul_const (ρ x * Q x)

/-- Exact dissipation on the original noncompact carrier with only first-order cutoffs. -/
theorem native_row_dissipation {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) : nativeRowDissipationContract S k := by
  unfold nativeRowDissipationContract
  intro hS hk hp hh c T K B hT hreg hslab Q W L _ hu hw hd hb
  have hf : rowFisherEstimate S k c T B :=
    native_row_fisher S k hS hk hp hh c T K B hT hreg hslab
  unfold rowSlabBounds at hslab
  obtain ⟨hK, _, hr, χ, hs, hv, ht, a, ha, he⟩ := hslab
  unfold rowDissipationIdentity
  intro g μ ρ A E
  let H := fun j r => ∫ x, cutValue (ρ r) (Q (c - r)) (χ j) x ∂μ r
  let G := fun j r => ∫ x, χ j x ^ 2 * A r x ∂μ r
  let F := fun r => ∫ x, rowFisherDensity (g r) (ρ r) x ∂μ r
  let b := fun j => T * (4 * (1 + L ^ 2) * K * a j)
  have hE (r : ℝ) (h : r ∈ Icc 0 T) :
      Integrable (fun x => ρ r x * Q (c - r) x) (μ r) ∧
        Tendsto (fun j => H j r) atTop (𝓝 (E r)) :=
    endpoint _ _ (hf.1 r h).1 (fun x => (hb r h x).2.1) χ hv ht
  have hG (j : ℕ) : Integrable (G j) (timeMeasure T) ∧
      (H j T - H j 0 - 2 * (∫ r, G j r ∂timeMeasure T)) ^ 2 ≤
        (L * (∫ r, G j r ∂timeMeasure T) + ∫ r, F r ∂timeMeasure T) * b j := by
    refine localized_balance S hS k hk Q W hu hd hh hT hreg hp hw (χ j) (hs j) (hv j)
      hK hf ?_
    intro r h
    exact ⟨fun x => ⟨((hr r h).2.2 x).1, (hb r h x).2⟩, he j r h⟩
  have hlim : Tendsto (fun j => ∫ r, G j r ∂timeMeasure T) atTop (𝓝 ((E T - E 0) / 2)) := by
    have h₁ := (hE T ⟨hT.le, le_rfl⟩).2.sub (hE 0 ⟨le_rfl, hT.le⟩).2
    have h₂ : Tendsto b atTop (𝓝 0) := by
      simpa only [mul_zero] using (ha.const_mul (4 * (1 + L ^ 2) * K)).const_mul T
    exact balance_limit h₁ h₂ (fun j => (hG j).2)
  have ha' : ∀ᵐ r ∂timeMeasure T, Measurable (A r) ∧ (∀ x, 0 ≤ A r x) ∧
      ∀ j, Integrable (fun x => χ j x ^ 2 * A r x) (μ r) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T))]
      with r h
    have hwt : Continuous (W (c - r)) := continuousOn_univ.mp
      (hw.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hreg r h, mem_univ _⟩))
    have hc : Continuous (A r) := (ρ r).contMDiff.continuous.mul hwt
    exact ⟨hc.measurable, fun x => mul_nonneg (hp _ (hreg r h) x).le (hb r h x).1,
      fun j => compact_weight (g r) (χ j) (hs j) hc⟩
  have hh' (j : ℕ) (x : M) : χ j x ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by nlinarith [(hv j x).1, (hv j x).2]⟩
  obtain ⟨hi, hi', heq⟩ :=
    integrate_exhaustion (timeMeasure T) μ A (fun j x => χ j x ^ 2) hh'
      (fun x => by simpa only [one_pow] using (ht x).pow 2) ha' (fun j => (hG j).1) hlim
  exact ⟨fun r h => (hE r h).1, hi, hi', by linarith only [heq]⟩

omit [T2Space M] [SigmaCompactSpace M] in
private lemma scalar_square (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    ΔG g (u * u) x = 2 * u x * ΔG g u x +
      2 * g.inner x (gradFun g u x) (gradFun g u x) := by
  have he : deriv (fun s : ℝ => s * s) = fun s => 2 * s := by
    funext s
    exact ((hasDerivAt_id' s).mul (hasDerivAt_id' s)).deriv.trans (by ring)
  have h := Δ_g_comp_smooth g u (fun s : ℝ => s * s) (contDiff_id.mul contDiff_id) x
  rw [he, ((hasDerivAt_id' (u x)).const_mul 2).deriv, mul_one] at h
  exact h

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma grad_square (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    g.inner x (gradFun g (u * u) x) (gradFun g (u * u) x) =
      4 * (u x) ^ 2 * g.inner x (gradFun g u x) (gradFun g u x) := by
  have hu := u.contMDiff.mdifferentiable (by simp) x
  have hg : gradFun g (u * u) x = (2 * u x) • gradFun g u x := by
    change gradFun g (fun y => u y * u y) x = _
    rw [Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hu hu, two_mul, add_smul]
  rw [hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The exact scalar heat variance with the final scalar norm retained. -/
theorem native_scalar_row_variance {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) : nativeScalarRowVarianceContract S k := by
  unfold nativeScalarRowVarianceContract
  intro hS hk hp hh c T K B hT hreg hs u R hu hd hb W
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hw := gradSq_joint S.family.metric D.regular_isOpen
    (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
      (G := S.family) Subset.rfl α i j) (fun t x => u t x) hu
  refine native_row_dissipation S k hS hk hp hh c T K B hT hreg hs
    (fun t => u t * u t) W (4 * R ^ 2) (by positivity) (hu.mul hu) hw.continuousOn ?_ ?_
  · intro t ht x
    have h := hd t ht x
    change HasDerivAt (fun s => u s x * u s x) _ t
    rw [scalar_square]
    convert h.mul h using 1
    dsimp only [W, Pi.mul_apply]
    ring
  intro r hr x
  let g := S.family.metric (c - r)
  have hn : 0 ≤ W (c - r) x := metric_inner_self_nonneg g x _
  have hm := pow_le_pow_left₀ (abs_nonneg _) (hb r hr x) 2
  rw [sq_abs] at hm
  refine ⟨hn, ?_, ?_⟩
  · change |u (c - r) x * u (c - r) x| ≤ 4 * R ^ 2
    rw [← sq, abs_of_nonneg (sq_nonneg _)]
    linarith only [hm, sq_nonneg R]
  apply (grad_square g (u (c - r)) x).trans_le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hn

end DifferentialGeometry.PDE.RicciFlow
end
