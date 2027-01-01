/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.RadialUniqueness
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
/-!
# Agreement and gluing of actual parametrix transport coefficients

The operators use actual squared Riemannian distance, the actual canonical
Laplacian, and a time derivative holding the geometric pole and point fixed.
Agreement is proved inductively on open time-pole-space overlaps. Radial
uniqueness applies on whole star-convex normal fibers, including the center.

Actual local smooth transport solutions are inputs. The global family is
constructed by choice of a containing open patch; agreement proves smoothness,
choice independence and the unchanged equations. No partition of unity changes
the amplitudes. Empty domains and empty covers of empty domains are permitted.

This constructs the gluing of supplied actual local coefficients. It does not
construct those local coefficients, prove quantitative jet bounds, or produce
a heat kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual heat operator with potential, differentiating time at fixed pole
and observation point. The product variable is (time, pole, point). -/
def coefficientHeatOperator (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (f : ℝ × (M × M) → ℝ) (q : ℝ × (M × M)) : ℝ :=
  deriv (fun r => f (r, q.2.1, q.2.2)) q.1 -
    laplacian (LeviCivita (g q.1)) (g q.1) (fun x => f (q.1, q.2.1, x)) q.2.2 +
    Q q.1 q.2.2 * f q

/-- The actual geometric transport coefficient, using squared Riemannian distance. -/
def geometricTransportCoefficient (g : ℝ → SmoothRiemannianMetric I M)
    (q : ℝ × (M × M)) : ℝ :=
  (laplacian (LeviCivita (g q.1)) (g q.1)
      (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2 -
    deriv (fun r => (riemannianEDistOf (g r) q.2.1 q.2.2).toReal ^ 2) q.1 -
    2 * Module.finrank ℝ E) / 4

/-- Agreement on a joint open germ gives agreement of the actual heat operator.
Equality on a fixed-time slice alone would not justify the first term. -/
theorem coefficientHeatOperator_congr_of_eventuallyEq
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {f h : ℝ × (M × M) → ℝ} {q : ℝ × (M × M)}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f q)
    (hh : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ h q)
    (heq : f =ᶠ[𝓝 q] h) : coefficientHeatOperator g Q f q = coefficientHeatOperator g Q h q := by
  have htime : (fun r => f (r, q.2.1, q.2.2)) =ᶠ[𝓝 q.1]
      (fun r => h (r, q.2.1, q.2.2)) :=
    heq.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hspace : (fun x => f (q.1, q.2.1, x)) =ᶠ[𝓝 q.2.2]
      (fun x => h (q.1, q.2.1, x)) :=
    heq.comp_tendsto (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have hi : ContMDiffAt I (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
      (fun x => (q.1, q.2.1, x)) q.2.2 :=
    contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id)
  have hlap := laplacian_congr_of_eventuallyEq (LeviCivita (g q.1)) (g q.1)
    (hf.comp q.2.2 hi) (hh.comp q.2.2 hi) hspace
  simp only [Function.comp_def] at hlap
  simp only [coefficientHeatOperator, htime.deriv_eq, hlap, heq.eq_of_nhds]
/-- The actual intrinsic transport operator of order j. -/
def coefficientTransportOperator (g : ℝ → SmoothRiemannianMetric I M) (j : ℕ)
    (f : ℝ × (M × M) → ℝ) (q : ℝ × (M × M)) : ℝ :=
  normalRadialDerivative (g q.1) q.2.1 (fun x => f (q.1, q.2.1, x)) q.2.2 +
    (geometricTransportCoefficient g q + j) * f q

/-- Restrict the actual normal domain over an open set of time-pole pairs. -/
def normalBasePatch (D : Set (ℝ × (M × M))) (U : Set (ℝ × M)) :
    Set (ℝ × (M × M)) := {q | q ∈ D ∧ (q.1, q.2.1) ∈ U}

private theorem isOpen_normalBasePatch {D : Set (ℝ × (M × M))}
    {U : Set (ℝ × M)} (hD : IsOpen D) (hU : IsOpen U) : IsOpen (normalBasePatch D U) :=
  hD.inter (hU.preimage (continuous_fst.prodMk continuous_snd.fst))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem coefficient_slice_smooth {D : Set (ℝ × (M × M))}
    {U : Set (ℝ × M)} {f : ℝ × (M × M) → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f (normalBasePatch D U))
    {t : ℝ} {p : M} (hp : (t, p) ∈ U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => f (t, p, x)) {x | (t, p, x) ∈ D} :=
  hf.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)).contMDiffOn
    (fun _ hx => ⟨hx, hp⟩)

section Agreement
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem normal_center_mem_target
    (g : ℝ → SmoothRiemannianMetric I M)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    {q : ℝ × (M × M)} (hq : q ∈ Φ.target)
    (hstar : StarConvex ℝ 0 {v : TangentSpace I q.2.1 |
      (q.1, (⟨q.2.1, v⟩ : TangentBundle I M)) ∈ Φ.source}) :
    (q.1, q.2.1, q.2.1) ∈ Φ.target := by
  obtain ⟨Ψ, hsrc, htgt, hΨ⟩ :=
    exists_expMap_slice_diffeomorph_of_parameter_graph g Φ hF q.1 q.2.1
  have hx : q.2.2 ∈ Ψ.target := by rw [htgt]; exact hq
  let v : TangentSpace I q.2.1 := Ψ.invFun q.2.2
  have hu : (q.1, (⟨q.2.1, v⟩ : TangentBundle I M)) ∈ Φ.source := by
    have h := Ψ.map_target hx
    rw [hsrc] at h
    exact h
  have hz := hstar.smul_mem hu (show (0 : ℝ) ≤ 0 from le_rfl) zero_le_one
  change (q.1, (⟨q.2.1, (0 : ℝ) • v⟩ : TangentBundle I M)) ∈ Φ.source at hz
  rw [zero_smul] at hz
  have ht := Φ.map_source hz
  change Φ.toFun (q.1, (⟨q.2.1, (0 : TangentSpace I q.2.1)⟩ : TangentBundle I M)) ∈ Φ.target at ht
  simpa only [hF, expMap_zero] using ht

/-- Two actual normalized transport recursions agree on their joint open overlap.
The forcing equality is derived by locality of the actual fixed-point heat operator. -/
theorem transport_coefficients_eqOn
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (hcomplete : ∀ q ∈ Φ.target, RiemannianMetricComplete (g q.1))
    (hstar : ∀ q ∈ Φ.target, StarConvex ℝ 0 {v : TangentSpace I q.2.1 |
      (q.1, (⟨q.2.1, v⟩ : TangentBundle I M)) ∈ Φ.source})
    {U V : Set (ℝ × M)} (hU : IsOpen U) (hV : IsOpen V)
    (ψ χ : ℕ → ℝ × (M × M) → ℝ)
    (hψ : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (ψ j) (normalBasePatch Φ.target U))
    (hχ : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (χ j) (normalBasePatch Φ.target V))
    (hpos : ∀ q ∈ normalBasePatch Φ.target V, 0 < χ 0 q)
    (hψ0 : ∀ b : ℝ × M, (b.1, b.2, b.2) ∈ Φ.target → b ∈ U →
      ψ 0 (b.1, b.2, b.2) = 1)
    (hχ0 : ∀ b : ℝ × M, (b.1, b.2, b.2) ∈ Φ.target → b ∈ V →
      χ 0 (b.1, b.2, b.2) = 1)
    (hψeq0 : ∀ q ∈ normalBasePatch Φ.target U, coefficientTransportOperator g 0 (ψ 0) q = 0)
    (hχeq0 : ∀ q ∈ normalBasePatch Φ.target V, coefficientTransportOperator g 0 (χ 0) q = 0)
    (hψeq : ∀ j q, q ∈ normalBasePatch Φ.target U →
      coefficientTransportOperator g (j + 1) (ψ (j + 1)) q = -coefficientHeatOperator g Q (ψ j) q)
    (hχeq : ∀ j q, q ∈ normalBasePatch Φ.target V →
      coefficientTransportOperator g (j + 1) (χ (j + 1)) q = -coefficientHeatOperator g Q (χ j) q) :
    ∀ j, EqOn (ψ j) (χ j) (normalBasePatch Φ.target (U ∩ V)) := by
  have hopenU := isOpen_normalBasePatch Φ.open_target hU
  have hopenV := isOpen_normalBasePatch Φ.open_target hV
  have hopenUV := isOpen_normalBasePatch Φ.open_target (hU.inter hV)
  have hsliceOpen (t : ℝ) (p : M) : IsOpen {x : M | (t, p, x) ∈ Φ.target} :=
    Φ.open_target.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  intro j
  induction j with
  | zero =>
    intro q hq
    have hqU : (q.1, q.2.1) ∈ U := hq.2.1
    have hqV : (q.1, q.2.1) ∈ V := hq.2.2
    have hψs := coefficient_slice_smooth (hψ 0) hqU
    have hχs := coefficient_slice_smooth (hχ 0) hqV
    have h := eq_zero_of_normal_radial_equation g q.1 q.2.1 (hcomplete q hq.1) Φ hF hd
      (hstar q hq.1) (fun x => χ 0 (q.1, q.2.1, x))
      (fun x => ψ 0 (q.1, q.2.1, x) - χ 0 (q.1, q.2.1, x))
      (fun x => geometricTransportCoefficient g (q.1, q.2.1, x)) 0
      (hχs.mdifferentiableOn (by simp)) ((hψs.sub hχs).mdifferentiableOn (by simp))
      (fun x hx => hpos _ ⟨hx, hqV⟩) ?_ ?_ ?_ q.2.2 hq.1
    · exact sub_eq_zero.mp h
    · intro x hx
      simpa only [coefficientTransportOperator, Nat.cast_zero, add_zero] using hχeq0 _ ⟨hx, hqV⟩
    · intro x hx
      rw [normalRadialDerivative_sub _ _
        ((hψs.contMDiffAt ((hsliceOpen _ _).mem_nhds hx)).mdifferentiableAt (by simp))
        ((hχs.contMDiffAt ((hsliceOpen _ _).mem_nhds hx)).mdifferentiableAt (by simp))]
      have h1 := hψeq0 _ ⟨hx, hqU⟩
      have h2 := hχeq0 _ ⟨hx, hqV⟩
      simp only [coefficientTransportOperator, Nat.cast_zero, add_zero] at h1 h2 ⊢
      linarith
    · intro _
      have hcenter := normal_center_mem_target g Φ hF hq.1 (hstar q hq.1)
      rw [hψ0 _ hcenter hqU, hχ0 _ hcenter hqV, sub_self]
  | succ j ih =>
    intro q hq
    have hqU : (q.1, q.2.1) ∈ U := hq.2.1
    have hqV : (q.1, q.2.1) ∈ V := hq.2.2
    have hψs := coefficient_slice_smooth (hψ (j + 1)) hqU
    have hχs := coefficient_slice_smooth (hχ (j + 1)) hqV
    have hχs0 := coefficient_slice_smooth (hχ 0) hqV
    have h := eq_zero_of_normal_radial_equation g q.1 q.2.1 (hcomplete q hq.1) Φ hF hd
      (hstar q hq.1) (fun x => χ 0 (q.1, q.2.1, x))
      (fun x => ψ (j + 1) (q.1, q.2.1, x) - χ (j + 1) (q.1, q.2.1, x))
      (fun x => geometricTransportCoefficient g (q.1, q.2.1, x)) (j + 1)
      (hχs0.mdifferentiableOn (by simp)) ((hψs.sub hχs).mdifferentiableOn (by simp))
      (fun x hx => hpos _ ⟨hx, hqV⟩) ?_ ?_ (by simp) q.2.2 hq.1
    · exact sub_eq_zero.mp h
    · intro x hx
      simpa only [coefficientTransportOperator, Nat.cast_zero, add_zero] using hχeq0 _ ⟨hx, hqV⟩
    · intro x hx
      rw [normalRadialDerivative_sub _ _
        ((hψs.contMDiffAt ((hsliceOpen _ _).mem_nhds hx)).mdifferentiableAt (by simp))
        ((hχs.contMDiffAt ((hsliceOpen _ _).mem_nhds hx)).mdifferentiableAt (by simp))]
      have hxU : (q.1, q.2.1, x) ∈ normalBasePatch Φ.target U := ⟨hx, hqU⟩
      have hxV : (q.1, q.2.1, x) ∈ normalBasePatch Φ.target V := ⟨hx, hqV⟩
      have he : ψ j =ᶠ[𝓝 (q.1, q.2.1, x)] χ j := by
        filter_upwards [hopenUV.mem_nhds (show (q.1, q.2.1, x) ∈
          normalBasePatch Φ.target (U ∩ V) from ⟨hx, hq.2⟩)] with z hz
        exact ih hz
      have hl := coefficientHeatOperator_congr_of_eventuallyEq g Q
        ((hψ j).contMDiffAt (hopenU.mem_nhds hxU))
        ((hχ j).contMDiffAt (hopenV.mem_nhds hxV)) he
      have h1 := hψeq j _ hxU
      have h2 := hχeq j _ hxV
      simp only [coefficientTransportOperator] at h1 h2
      rw [hl] at h1
      linarith
/-- Local actual transport coefficients glue to one smooth family on the original
normal domain, with the same equations and center normalization. -/
theorem exists_glued_transport_coefficients
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (hcomplete : ∀ q ∈ Φ.target, RiemannianMetricComplete (g q.1))
    (hstar : ∀ q ∈ Φ.target, StarConvex ℝ 0 {v : TangentSpace I q.2.1 |
      (q.1, (⟨q.2.1, v⟩ : TangentBundle I M)) ∈ Φ.source})
    {ι : Type*} (U : ι → Set (ℝ × M)) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ q ∈ Φ.target, ∃ i, (q.1, q.2.1) ∈ U i)
    (ψ : ι → ℕ → ℝ × (M × M) → ℝ)
    (hψ : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (ψ i j) (normalBasePatch Φ.target (U i)))
    (hpos : ∀ i q, q ∈ normalBasePatch Φ.target (U i) → 0 < ψ i 0 q)
    (hzero : ∀ i (b : ℝ × M), (b.1, b.2, b.2) ∈ Φ.target → b ∈ U i →
      ψ i 0 (b.1, b.2, b.2) = 1)
    (heq0 : ∀ i q, q ∈ normalBasePatch Φ.target (U i) →
      coefficientTransportOperator g 0 (ψ i 0) q = 0)
    (heq : ∀ i j q, q ∈ normalBasePatch Φ.target (U i) →
      coefficientTransportOperator g (j + 1) (ψ i (j + 1)) q =
        -coefficientHeatOperator g Q (ψ i j) q) :
    ∃ f : ℕ → ℝ × (M × M) → ℝ,
      (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (f j) Φ.target) ∧
      (∀ i j, EqOn (f j) (ψ i j) (normalBasePatch Φ.target (U i))) ∧
      (∀ q ∈ Φ.target, 0 < f 0 q) ∧
      (∀ b : ℝ × M, (b.1, b.2, b.2) ∈ Φ.target → f 0 (b.1, b.2, b.2) = 1) ∧
      (∀ q ∈ Φ.target, coefficientTransportOperator g 0 (f 0) q = 0) ∧
      (∀ j q, q ∈ Φ.target → coefficientTransportOperator g (j + 1) (f (j + 1)) q =
        -coefficientHeatOperator g Q (f j) q) := by
  classical
  have hagree (i k : ι) : ∀ j,
      EqOn (ψ i j) (ψ k j) (normalBasePatch Φ.target (U i ∩ U k)) :=
    transport_coefficients_eqOn g Q Φ hF hd hcomplete hstar (hU i) (hU k)
      (ψ i) (ψ k) (hψ i) (hψ k) (hpos k) (hzero i) (hzero k)
      (heq0 i) (heq0 k) (heq i) (heq k)
  let f : ℕ → ℝ × (M × M) → ℝ := fun j q =>
    if h : ∃ i, q ∈ normalBasePatch Φ.target (U i) then ψ h.choose j q else 0
  have hlocal (i : ι) (j : ℕ) : EqOn (f j) (ψ i j) (normalBasePatch Φ.target (U i)) := by
    intro q hq
    have hex : ∃ k, q ∈ normalBasePatch Φ.target (U k) := ⟨i, hq⟩
    dsimp only [f]
    rw [dite_eq_left hex]
    exact hagree hex.choose i j ⟨hq.1, hex.choose_spec.2, hq.2⟩
  have hopen (i : ι) := isOpen_normalBasePatch Φ.open_target (hU i)
  have hfevent (i : ι) (j : ℕ) {q : ℝ × (M × M)}
      (hq : q ∈ normalBasePatch Φ.target (U i)) : f j =ᶠ[𝓝 q] ψ i j := by
    filter_upwards [(hopen i).mem_nhds hq] with z hz
    exact hlocal i j hz
  have hfsmooth : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (f j) Φ.target := by
    intro j q hq
    obtain ⟨i, hi⟩ := hcover q hq
    exact (((hψ i j).contMDiffAt ((hopen i).mem_nhds ⟨hq, hi⟩)).congr_of_eventuallyEq
      (hfevent i j ⟨hq, hi⟩)).contMDiffWithinAt
  have hR (i : ι) (j : ℕ) {q : ℝ × (M × M)}
      (hq : q ∈ normalBasePatch Φ.target (U i)) :
      coefficientTransportOperator g j (f j) q = coefficientTransportOperator g j (ψ i j) q := by
    have hspace : (fun x => f j (q.1, q.2.1, x)) =ᶠ[𝓝 q.2.2]
        (fun x => ψ i j (q.1, q.2.1, x)) :=
      (hfevent i j hq).comp_tendsto
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
    have hg : gradientFun (g q.1) (fun x => f j (q.1, q.2.1, x)) q.2.2 =
        gradientFun (g q.1) (fun x => ψ i j (q.1, q.2.1, x)) q.2.2 := by
      unfold gradientFun
      congr 1
      apply LinearMap.ext
      intro v
      change mvfderiv I (fun x => f j (q.1, q.2.1, x)) q.2.2 v =
        mvfderiv I (fun x => ψ i j (q.1, q.2.1, x)) q.2.2 v
      rw [mvfderiv_real_eq_mfderiv, mvfderiv_real_eq_mfderiv, hspace.mfderiv_eq]
      rfl
    simp only [coefficientTransportOperator, normalRadialDerivative, hg, hlocal i j hq]
  refine ⟨f, hfsmooth, hlocal, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi⟩ := hcover q hq
    rw [hlocal i 0 ⟨hq, hi⟩]
    exact hpos i q ⟨hq, hi⟩
  · intro b hb
    obtain ⟨i, hi⟩ := hcover (b.1, b.2, b.2) hb
    rw [hlocal i 0 ⟨hb, hi⟩]
    exact hzero i b hb hi
  · intro q hq
    obtain ⟨i, hi⟩ := hcover q hq
    rw [hR i 0 ⟨hq, hi⟩]
    exact heq0 i q ⟨hq, hi⟩
  · intro j q hq
    obtain ⟨i, hi⟩ := hcover q hq
    have hqi : q ∈ normalBasePatch Φ.target (U i) := ⟨hq, hi⟩
    rw [hR i (j + 1) hqi, heq i j q hqi]
    congr 1
    exact (coefficientHeatOperator_congr_of_eventuallyEq g Q
      ((hfsmooth j).contMDiffAt (Φ.open_target.mem_nhds hq))
      ((hψ i j).contMDiffAt ((hopen i).mem_nhds hqi)) (hfevent i j hqi)).symm

/-- The global actual normalized family is unique on the normal domain. -/
theorem transport_coefficients_unique
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (hcomplete : ∀ q ∈ Φ.target, RiemannianMetricComplete (g q.1))
    (hstar : ∀ q ∈ Φ.target, StarConvex ℝ 0 {v : TangentSpace I q.2.1 |
      (q.1, (⟨q.2.1, v⟩ : TangentBundle I M)) ∈ Φ.source})
    (ψ χ : ℕ → ℝ × (M × M) → ℝ)
    (hψ : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) Φ.target)
    (hχ : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (χ j) Φ.target)
    (hpos : ∀ q ∈ Φ.target, 0 < χ 0 q)
    (hψ0 : ∀ b : ℝ × M, (b.1, b.2, b.2) ∈ Φ.target → ψ 0 (b.1, b.2, b.2) = 1)
    (hχ0 : ∀ b : ℝ × M, (b.1, b.2, b.2) ∈ Φ.target → χ 0 (b.1, b.2, b.2) = 1)
    (hψeq0 : ∀ q ∈ Φ.target, coefficientTransportOperator g 0 (ψ 0) q = 0)
    (hχeq0 : ∀ q ∈ Φ.target, coefficientTransportOperator g 0 (χ 0) q = 0)
    (hψeq : ∀ j q, q ∈ Φ.target → coefficientTransportOperator g (j + 1) (ψ (j + 1)) q =
      -coefficientHeatOperator g Q (ψ j) q)
    (hχeq : ∀ j q, q ∈ Φ.target → coefficientTransportOperator g (j + 1) (χ (j + 1)) q =
      -coefficientHeatOperator g Q (χ j) q) : ∀ j, EqOn (ψ j) (χ j) Φ.target := by
  have hset : normalBasePatch Φ.target (univ : Set (ℝ × M)) = Φ.target := by
    ext q
    simp only [normalBasePatch, mem_ofPred_eq, mem_univ, and_true]
  have h := transport_coefficients_eqOn g Q Φ hF hd hcomplete hstar
    (U := univ) (V := univ) isOpen_univ isOpen_univ ψ χ
    (fun j => hset.symm ▸ hψ j) (fun j => hset.symm ▸ hχ j)
    (fun q hq => hpos q hq.1) (fun b hb _ => hψ0 b hb) (fun b hb _ => hχ0 b hb)
    (fun q hq => hψeq0 q hq.1) (fun q hq => hχeq0 q hq.1)
    (fun j q hq => hψeq j q hq.1) (fun j q hq => hχeq j q hq.1)
  simpa only [inter_self, hset] using h

end Agreement
end HeatParametrix
