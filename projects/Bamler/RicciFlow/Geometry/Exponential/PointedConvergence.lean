/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ModelConvergence
import RicciFlow.Geometry.Exponential.LocalMetricExtension
import RicciFlow.Geometry.Exponential.LocalExtensionNaturality

/-! # Actual exponential convergence in varying pointed coordinates -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (P : ℕ → Type*) [∀ i, TopologicalSpace (P i)] [∀ i, ChartedSpace H (P i)]
  [∀ i, IsManifold I ∞ (P i)] [∀ i, T2Space (P i)] [∀ i, SigmaCompactSpace (P i)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem coordinate_exp_convergence_of_uniform_bounds
    (g : ∀ i, SmoothRiemannianMetric I (P i))
    (hcomplete : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, P i) (c : ∀ i, NormalBallChart (I := I) (p i))
    {R : ℝ} (hc : ∀ i, (c i).radius = R)
    (q : NNReal) (hq : 0 < q) (hqR : 6 * (q : ℝ) < R)
    (hbound : ∀ i z, z ∈ Metric.ball (0 : E) R → ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (c i).metric (g i) z v v ∧
        (c i).metric (g i) z v v ≤ 2 * ‖v‖ ^ 2)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (fun i => (c i).metric (g i)) (fun _ => innerSL ℝ (E := E))) :
    MapCInfConvergenceOnCompacts (Metric.ball (0 : E) q)
      (fun i v => (c i).inv (expMap (g i) (p i) (mfderiv 𝓘(ℝ, E) I (c i).hom 0 v))) id ∧
      ∀ i, ContDiffOn ℝ (E := E) (F := E) ∞
        (fun v : E => (c i).inv (expMap (g i) (p i) (mfderiv 𝓘(ℝ, E) I (c i).hom 0 v)))
        (Metric.ball (0 : E) q) := by
  let S : ℝ := (6 * (q : ℝ) + R) / 2
  have hq' : 0 < (q : ℝ) := hq
  have hS : 0 < S := by dsimp only [S]; linarith
  have hSR : S < R := by dsimp only [S]; linarith
  have hqS : 6 * (q : ℝ) < S := by dsimp only [S]; linarith
  have hext (i : ℕ) : ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E,
      RiemannianMetricComplete G ∧
      (∀ x ∈ Metric.closedBall (0 : E) S, ∀ v w : E,
        G.inner x v w = (c i).metric (g i) x v w) ∧
      ∀ x v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧
        G.inner x v v ≤ 2 * ‖v‖ ^ 2 := by
    let _ : SigmaCompactSpace (c i).ball := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) (c i).ball.isOpen)
    have hRU : Metric.ball (0 : E) R ⊆ (c i).ball := by
      change Metric.ball (0 : E) R ⊆ Metric.ball (0 : E) (c i).radius
      rw [hc i]
    have hlocal (x : (c i).ball) (v w : E) :
        ((c i).localMetric (g i)).inner x v w = (c i).metric (g i) x v w := by
      simpa only [tangentSpaceModelContinuousLinearEquiv_symm_apply] using
        (c i).localMetric_inner (g i) x v w
    obtain ⟨G, hG, heq, hb⟩ := exists_complete_model_metric_extension_with_bounds
      (c i).ball ((c i).localMetric (g i)) hS hSR hRU (fun x v => by
        rw [hlocal x v v]
        apply hbound i x
        rw [← hc i]
        exact x.property)
    refine ⟨G, hG, ?_, hb⟩
    intro x hx v w
    exact (heq x hx v w).trans (hlocal _ v w)
  choose G hG heq hb using hext
  have hGc : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) S)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (fun i x => (G i).inner x)
      (fun _ => innerSL ℝ (E := E)) := by
    have hres : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) S)
        (fun i => (c i).metric (g i)) (fun _ => innerSL ℝ (E := E)) :=
      fun K hK hKU k => hconv K hK (hKU.trans (Metric.ball_subset_ball hSR.le)) k
    apply hres.congr Metric.isOpen_ball
    · intro i x hx
      ext v w
      exact heq i x (Metric.ball_subset_closedBall hx) v w
    · intro x _
      rfl
  have hB : IsCoercive (innerSL ℝ (E := E)) := by
    refine ⟨1, by norm_num, ?_⟩
    intro v
    change 1 * ‖v‖ * ‖v‖ ≤ inner ℝ v v
    rw [one_mul, real_inner_self_eq_norm_sq, pow_two]
  have hmodel := expMap_zero_convergence_of_model_metric_convergence G hG
    (innerSL ℝ (E := E)) hB q hq hqS (Eventually.of_forall (fun i _ _ v => hb i _ v)) hGc
  have hcoord (i : ℕ) (v : E) (hv : v ∈ Metric.ball (0 : E) q) :
      (c i).inv (expMap (g i) (p i) (mfderiv 𝓘(ℝ, E) I (c i).hom 0 v)) =
        expMap (G i) 0 v := by
    let U : Opens E := ⟨Metric.ball (0 : E) S, Metric.isOpen_ball⟩
    have hU : (U : Set E) ⊆ (c i).restrictBall.source := by
      rw [NormalBallChart.restrict_ball_source, hc i]
      exact Metric.ball_subset_ball hSR.le
    have hpres : ∀ x ∈ U, ∀ v w : E,
        (G i).inner x v w = (g i).inner ((c i).restrictBall x)
          (mfderiv 𝓘(ℝ, E) I (c i).restrictBall x v)
          (mfderiv 𝓘(ℝ, E) I (c i).restrictBall x w) := by
      intro x hx v w
      exact (heq i x (Metric.ball_subset_closedBall hx) v w).trans
        ((c i).metric_apply (g i) x v w)
    have hmargin : ‖(0 : E)‖ + 2 * ‖v‖ < S := by
      rw [Metric.mem_ball, dist_zero_right] at hv
      rw [norm_zero]
      linarith [q.coe_nonneg]
    have h := coordinate_expMap_eq_of_model_extension (G i) (hG i) (g i) (hcomplete i)
      (c i).restrictBall U hU (Subset.rfl : Metric.ball (0 : E) S ⊆ U)
      hpres (hb i) 0 v hmargin
    change (c i).inv (expMap (g i) ((c i).hom 0)
      (mfderiv 𝓘(ℝ, E) I (c i).hom 0 v)) = expMap (G i) 0 v at h
    rw [(c i).map_zero] at h
    exact h
  refine ⟨hmodel.congr Metric.isOpen_ball hcoord (fun _ _ => rfl), ?_⟩
  intro i
  have hs : ContDiff ℝ ∞ (fun v : E => expMap (G i) 0 v) :=
    (contDiff_model_expMap_of_complete (G i) (hG i)).comp
      (contDiff_const.prodMk contDiff_id)
  exact hs.contDiffOn.congr (hcoord i)


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smooth convergence of actual pointed coordinate metrics to Euclidean
produces convergence of actual coordinate exponentials, including uniform
first derivatives on every closed tangent ball with the stated strict margins. -/
theorem coordinate_exponential_convergence
    (g : ∀ i, SmoothRiemannianMetric I (P i))
    (hcomplete : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, P i) (c : ∀ i, NormalBallChart (I := I) (p i))
    {R : ℝ} (hc : ∀ i, (c i).radius = R)
    (q : NNReal) (hq : 0 < q) (hqR : 6 * (q : ℝ) < R) {a : ℝ} (ha : a < (q : ℝ))
    (hbound : ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (c i).metric (g i) z v v ∧
        (c i).metric (g i) z v v ≤ 2 * ‖v‖ ^ 2)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) R)
      (fun i => (c i).metric (g i)) (fun _ => innerSL ℝ (E := E))) :
    MapCInfConvergenceOnCompacts (Metric.ball (0 : E) q)
      (fun i v => (c i).inv (expMap (g i) (p i) (mfderiv 𝓘(ℝ, E) I (c i).hom 0 v))) id ∧
    TendstoUniformlyOn
      (fun i v => fderiv ℝ (fun w : E =>
        (c i).inv (expMap (g i) (p i) (mfderiv 𝓘(ℝ, E) I (c i).hom 0 w))) v)
      (fun _ => ContinuousLinearMap.id ℝ E) atTop (Metric.closedBall (0 : E) a) ∧
    ∀ᶠ i in atTop, ∀ v ∈ Metric.closedBall (0 : E) a,
      DifferentiableAt ℝ (fun w : E =>
        (c i).inv (expMap (g i) (p i) (mfderiv 𝓘(ℝ, E) I (c i).hom 0 w))) v := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let ψ : ℕ → E → E := fun i v =>
    (c i).inv (expMap (g i) (p i) (mfderiv 𝓘(ℝ, E) I (c i).hom 0 v))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hs := coordinate_exp_convergence_of_uniform_bounds (fun i => P (i + N))
    (fun i => g (i + N)) (fun i => hcomplete (i + N)) (fun i => p (i + N))
    (fun i => c (i + N)) (fun i => hc (i + N)) q hq hqR
    (fun i => hN (i + N) (by omega)) (hconv.comp_subseq (strictMono_id.add_const N))
  have hseq : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) q)
      (fun i => ψ (i + N)) id := hs.1
  have hseqcd : ∀ i, ContDiffOn ℝ ∞ (ψ (i + N)) (Metric.ball (0 : E) q) := hs.2
  refine ⟨?_, ?_, ?_⟩
  · intro K hK hKU k ε hε
    obtain ⟨n, hn⟩ := hseq K hK hKU k ε hε
    refine ⟨n + N, fun i hi j hj x hx => ?_⟩
    have h := hn (i - N) (by omega) j hj x hx
    change mapDerivNorm j (ψ (i - N + N)) id x ≤ ε at h
    rw [Nat.sub_add_cancel (by omega : N ≤ i)] at h
    exact h
  · have hd := hseq.fderivOn Metric.isOpen_ball hseqcd contDiff_id.contDiffOn
    have hu := tendstoUniformlyOn_of_cPConvergence
      (hd (Metric.closedBall (0 : E) a) (isCompact_closedBall _ _)
        (Metric.closedBall_subset_ball ha) 0)
    simp only [fderiv_id] at hu
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hu ε hε)
    refine eventually_atTop.mpr ⟨n + N, fun i hi x hx => ?_⟩
    have h := hn (i - N) (by omega) x hx
    rw [Nat.sub_add_cancel (by omega : N ≤ i)] at h
    exact h
  · refine eventually_atTop.mpr ⟨N, fun i hi v hv => ?_⟩
    have hd := hseqcd (i - N)
    rw [Nat.sub_add_cancel hi] at hd
    exact (hd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball ha hv))).differentiableAt (by simp)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The exact Revision 48 coordinate radii: spatial radius 20(L+1), smooth
exponential convergence on tangent radius 3(L+1), and uniform first derivatives
on the closed tangent radius 2(L+1). -/
theorem coordinate_exponential_convergence_revision48
    (g : ∀ i, SmoothRiemannianMetric I (P i))
    (hcomplete : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, P i) (c : ∀ i, NormalBallChart (I := I) (p i))
    {L : ℝ} (hL : 0 < L) (hc : ∀ i, (c i).radius = 20 * (L + 1))
    (hbound : ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (0 : E) (20 * (L + 1)), ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (c i).metric (g i) z v v ∧
        (c i).metric (g i) z v v ≤ 2 * ‖v‖ ^ 2)
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (20 * (L + 1)))
      (fun i => (c i).metric (g i)) (fun _ => innerSL ℝ (E := E))) :
    MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (3 * (L + 1)))
      (fun i v => (c i).inv (expMap (g i) (p i) (mfderiv 𝓘(ℝ, E) I (c i).hom 0 v))) id ∧
    TendstoUniformlyOn
      (fun i v => fderiv ℝ (fun w : E =>
        (c i).inv (expMap (g i) (p i) (mfderiv 𝓘(ℝ, E) I (c i).hom 0 w))) v)
      (fun _ => ContinuousLinearMap.id ℝ E) atTop
      (Metric.closedBall (0 : E) (2 * (L + 1))) ∧
    ∀ᶠ i in atTop, ∀ v ∈ Metric.closedBall (0 : E) (2 * (L + 1)),
      DifferentiableAt ℝ (fun w : E =>
        (c i).inv (expMap (g i) (p i) (mfderiv 𝓘(ℝ, E) I (c i).hom 0 w))) v := by
  let q : NNReal := ⟨3 * (L + 1), by positivity⟩
  have hq : 0 < q := by change (0 : ℝ) < 3 * (L + 1); linarith
  have hqR : 6 * (q : ℝ) < 20 * (L + 1) := by
    change 6 * (3 * (L + 1)) < 20 * (L + 1)
    linarith
  have ha : 2 * (L + 1) < (q : ℝ) := by
    change 2 * (L + 1) < 3 * (L + 1)
    linarith
  exact coordinate_exponential_convergence P g hcomplete p c hc q hq hqR ha hbound hconv

end RicciFlow.Geometry.Exponential
