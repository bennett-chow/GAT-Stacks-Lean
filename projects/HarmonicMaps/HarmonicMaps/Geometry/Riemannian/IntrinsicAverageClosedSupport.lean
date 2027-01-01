/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import HarmonicMaps.Geometry.Riemannian.UniformIntrinsicAverage
import Mathlib.Topology.Algebra.Support
import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! # Closed-support localization and fixed-subfamily germs of the same intrinsic average

A fixed subfamily retains the full physical, frozen, scalar and coordinate
germs when omitted closed supports miss the supplied patch. The original
weights and endpoint maps are retained; no chart or plane is reselected.

Source: Chow--Jiang--Naber, Chapter6,
c:reifenberg:intrinsic_full_graph_buffer, working revision V197.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

open Classical in
/-- The vector fibers may vary with the point. Only the scalar weights have
a topology; the omitted weighted vectors vanish without any regularity input. -/
private theorem sum_smul_eventually_filter_tsupport
    {X α : Type*} [TopologicalSpace X] {V : X → Type*}
    [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
    (s : Finset α) (φ : α → X → ℝ) (v : α → (x : X) → V x) (q : X) :
    ∀ᶠ x in 𝓝 q, (∑ i ∈ s, φ i x • v i x) =
      ∑ i ∈ s.filter (fun i => q ∈ tsupport (φ i)), φ i x • v i x := by
  classical
  have hzero : ∀ᶠ x in 𝓝 q, ∀ i ∈ s, q ∉ tsupport (φ i) → φ i x = 0 := by
    apply (Filter.eventually_all_finset s).mpr
    intro i _hi
    by_cases hqi : q ∈ tsupport (φ i)
    · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hqi)
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hqi] with x hx
      exact fun _ => hx
  filter_upwards [hzero] with x hx
  symm
  apply Finset.sum_subset (Finset.filter_subset _ s)
  intro i hi hnot
  have hqi : q ∉ tsupport (φ i) :=
    fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
  rw [hx i hi hqi, zero_smul]

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

open Classical in
/-- Restricting to the indices whose closed weight supports contain `q`
preserves the actual vector average, exponential update, frozen logarithm sum,
and scalar sum as germs at `q`. No endpoint or logarithm regularity is required. -/
theorem finite_log_average_germs_filter_tsupport
    (g : SmoothRiemannianMetric I M)
    (L : (x : M) → M → TangentSpace I x)
    {α : Type*} (s : Finset α) (φ : α → M → ℝ) (P : α → M → M) (q : M) :
    let J := s.filter (fun i => q ∈ tsupport (φ i))
    let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
    let VJ : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
    let Q : M → M := fun x => expMap (I := I) g x (V x)
    let QJ : M → M := fun x => expMap (I := I) g x (VJ x)
    let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
    let FJ : M → TangentSpace I q := fun x => ∑ i ∈ J, φ i x • L q (P i x)
    (∀ᶠ x in 𝓝 q, V x = VJ x) ∧ Q =ᶠ[𝓝 q] QJ ∧ F =ᶠ[𝓝 q] FJ ∧
      (fun x => ∑ i ∈ s, φ i x) =ᶠ[𝓝 q] (fun x => ∑ i ∈ J, φ i x) := by
  classical
  dsimp only
  have hV := sum_smul_eventually_filter_tsupport s φ (fun i x => L x (P i x)) q
  have hF := sum_smul_eventually_filter_tsupport s φ (fun i x => L q (P i x)) q
  refine ⟨hV, ?_, hF, ?_⟩
  · filter_upwards [hV] with x hx
    exact congrArg (expMap (I := I) g x) hx
  · change ∀ᶠ x in 𝓝 q, (∑ i ∈ s, φ i x) =
      ∑ i ∈ s.filter (fun i => q ∈ tsupport (φ i)), φ i x
    simpa only [smul_eq_mul, mul_one] using
      (sum_smul_eventually_filter_tsupport (V := fun _ : M => ℝ)
        s φ (fun _ _ => (1 : ℝ)) q)

end Germ

section Uniform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

open Classical in
/-- Closed-support localization of the physical-scale estimate for the original
global finite logarithm average. Inactive endpoint maps and inactive weights
need no differentiability, distance, or positivity hypotheses. The conclusion
retains the original global `Q`, the original frozen sum, and the total weight
over the full finite family. -/
theorem norm_finite_log_average_frozen_error_le_on_uniform_ball_of_tsupport
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (x : M) → M → TangentSpace I x),
      Φ.source = {v | v.proj ∈ riemannianBallOf g p (3 / 2) ∧
        Real.sqrt (g.inner v.proj v.snd v.snd) < 4 * ρ} →
      Φ.target = {b | b.1 ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g b.1 b.2 < ENNReal.ofReal (4 * ρ)} →
      (∀ v ∈ Φ.source,
        Φ v = (v.proj, expMap (I := I) g v.proj v.snd)) →
      (∀ b ∈ Φ.target,
        (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = Φ.symm b) →
      ∀ {α : Type*} (s : Finset α) (φ : α → M → ℝ) (P : α → M → M)
        (q : M), q ∈ riemannianBallOf g p 1 →
        ∀ ell : ℝ, 0 ≤ ell → ell ≤ ρ →
        (∀ i ∈ s, q ∈ tsupport (φ i) → MDifferentiableAt I 𝓘(ℝ, ℝ) (φ i) q) →
        (∀ i ∈ s, q ∈ tsupport (φ i) → MDifferentiableAt I I (P i) q) →
        (∀ i ∈ s, q ∈ tsupport (φ i) → 0 ≤ φ i q) →
        (∑ i ∈ s, φ i q ≤ 1) →
        (∀ i ∈ s, q ∈ tsupport (φ i) →
          riemannianEDistOf g q (P i q) ≤ ENNReal.ofReal ell) →
        let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
        let Q : M → M := fun x => expMap (I := I) g x (V x)
        let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
        (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source ∧ V q ∈ expDomain g q ∧
          (q, Q q) ∈ Φ.target ∧ L q (Q q) = V q ∧
          riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell ∧
          MDifferentiableAt I I Q q ∧
          MDifferentiableAt I 𝓘(ℝ, TangentSpace I q) F q ∧
          ∀ X : TangentSpace I q,
            let Z := mvfderiv I (L q) (Q q) (mfderiv I I Q q X) -
              mvfderiv I F q X - (1 - ∑ i ∈ s, φ i q) • X
            Real.sqrt (g.inner q Z Z) ≤
              (2 * K ^ 2 * ell ^ 2) * Real.sqrt (g.inner q X X) := by
  classical
  dsimp only
  intro Φ L hsource htarget hforward htotal α s φ P q hq ell hell hellρ
    hφ hP ha hsum hdist
  let J := s.filter (fun i => q ∈ tsupport (φ i))
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
  let VJ : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let QJ : M → M := fun x => expMap (I := I) g x (VJ x)
  let F : M → TangentSpace I q := fun x => ∑ i ∈ s, φ i x • L q (P i x)
  let FJ : M → TangentSpace I q := fun x => ∑ i ∈ J, φ i x • L q (P i x)
  obtain ⟨hV, hQ, hF, hθ⟩ := finite_log_average_germs_filter_tsupport g L s φ P q
  change (∀ᶠ x in 𝓝 q, V x = VJ x) at hV
  change Q =ᶠ[𝓝 q] QJ at hQ
  change F =ᶠ[𝓝 q] FJ at hF
  have hVq : V q = VJ q := hV.self_of_nhds
  have hQq : Q q = QJ q := hQ.eq_of_nhds
  have hθq : (∑ i ∈ s, φ i q) = ∑ i ∈ J, φ i q := hθ.eq_of_nhds
  have hJsum : ∑ i ∈ J, φ i q ≤ 1 := by
    rw [← hθq]
    exact hsum
  obtain ⟨hVsrc, hVdom, hQtgt, hLQ, hdQ, hQdiff, hFdiff, herror⟩ :=
    norm_finite_log_average_frozen_error_le_on_uniform_ball g p hK hι hinj hsec
      Φ L hsource htarget hforward htotal J φ P q hq ell hell hellρ
      (fun i hi => hφ i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      (fun i hi => hP i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      (fun i hi => ha i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      hJsum (fun i hi =>
        hdist i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  change (⟨q, VJ q⟩ : TangentBundle I M) ∈ Φ.source at hVsrc
  change VJ q ∈ expDomain g q at hVdom
  change (q, QJ q) ∈ Φ.target at hQtgt
  change L q (QJ q) = VJ q at hLQ
  change riemannianEDistOf g q (QJ q) ≤ ENNReal.ofReal ell at hdQ
  change MDifferentiableAt I I QJ q at hQdiff
  change MDifferentiableAt I 𝓘(ℝ, TangentSpace I q) FJ q at hFdiff
  have hDF : mvfderiv I F q = mvfderiv I FJ q := by
    simp only [mvfderiv, hF.mfderiv_eq]
    rfl
  -- Only equal endpoint values are compared. The following model-valued
  -- derivative equality is the existing `EventuallyEq.mfderiv_eq` transport;
  -- it does not identify tangent spaces at unequal physical points.
  have hDQ : (mfderiv I I Q q : E →L[ℝ] E) = mfderiv I I QJ q := by
    rw [hQ.mfderiv_eq]
    rfl
  have hB (X : TangentSpace I q) :
      mvfderiv I (L q) (Q q) (mfderiv I I Q q X) =
        mvfderiv I (L q) (QJ q) (mfderiv I I QJ q X) := by
    rw [hDQ, hQq]
  refine ⟨?_, ?_, ?_, ?_, ?_, hQdiff.congr_of_eventuallyEq hQ,
    hFdiff.congr_of_eventuallyEq hF, ?_⟩
  · change (⟨q, V q⟩ : TangentBundle I M) ∈ Φ.source
    rw [hVq]
    exact hVsrc
  · change V q ∈ expDomain g q
    rw [hVq]
    exact hVdom
  · change (q, Q q) ∈ Φ.target
    rw [hQq]
    exact hQtgt
  · change L q (Q q) = V q
    rw [hQq, hVq]
    exact hLQ
  · change riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell
    rw [hQq]
    exact hdQ
  · intro X
    change Real.sqrt (g.inner q
      (mvfderiv I (L q) (Q q) (mfderiv I I Q q X) -
        mvfderiv I F q X - (1 - ∑ i ∈ s, φ i q) • X)
      (mvfderiv I (L q) (Q q) (mfderiv I I Q q X) -
        mvfderiv I F q X - (1 - ∑ i ∈ s, φ i q) • X)) ≤
      (2 * K ^ 2 * ell ^ 2) * Real.sqrt (g.inner q X X)
    rw [hB X, hDF, hθq]
    exact herror X

end Uniform

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

open Classical in
/-- A fixed local subfamily retains the same four germs at every point of a
patch disjoint from the closed supports of the omitted weights. Neither the
patch nor the endpoint maps require regularity. The varying vector fibers
are compared only at the same nearby physical point. -/
theorem finite_log_average_germs_fixed_subfamily
    (g : SmoothRiemannianMetric I M)
    (L : (x : M) → M → TangentSpace I x)
    {α : Type*} (Jlocal Jfull : Finset α) (hsub : Jlocal ⊆ Jfull)
    (φ : α → M → ℝ) (P : α → M → M) (W : Set M)
    (homit : ∀ i ∈ Jfull, i ∉ Jlocal → ∀ q ∈ W, q ∉ tsupport (φ i)) :
    let Vfull : (x : M) → TangentSpace I x :=
      fun x => ∑ i ∈ Jfull, φ i x • L x (P i x)
    let Vlocal : (x : M) → TangentSpace I x :=
      fun x => ∑ i ∈ Jlocal, φ i x • L x (P i x)
    let Qfull : M → M := fun x => expMap (I := I) g x (Vfull x)
    let Qlocal : M → M := fun x => expMap (I := I) g x (Vlocal x)
    ∀ q ∈ W,
      let Ffull : M → TangentSpace I q :=
        fun x => ∑ i ∈ Jfull, φ i x • L q (P i x)
      let Flocal : M → TangentSpace I q :=
        fun x => ∑ i ∈ Jlocal, φ i x • L q (P i x)
      (∀ᶠ x in 𝓝 q, Vfull x = Vlocal x) ∧
        Qfull =ᶠ[𝓝 q] Qlocal ∧ Ffull =ᶠ[𝓝 q] Flocal ∧
        (fun x => ∑ i ∈ Jfull, φ i x) =ᶠ[𝓝 q]
          (fun x => ∑ i ∈ Jlocal, φ i x) := by
  classical
  dsimp only
  intro q hq
  have hfilters : Jfull.filter (fun i => q ∈ tsupport (φ i)) =
      Jlocal.filter (fun i => q ∈ tsupport (φ i)) := by
    ext i
    constructor
    · intro hi
      obtain ⟨hifull, hsupport⟩ := Finset.mem_filter.mp hi
      have hilocal : i ∈ Jlocal := by
        by_contra hnot
        exact homit i hifull hnot q hq hsupport
      exact Finset.mem_filter.mpr ⟨hilocal, hsupport⟩
    · intro hi
      obtain ⟨hilocal, hsupport⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hsub hilocal, hsupport⟩
  obtain ⟨hVfull, hQfull, hFfull, hθfull⟩ :=
    finite_log_average_germs_filter_tsupport g L Jfull φ P q
  obtain ⟨hVlocal, hQlocal, hFlocal, hθlocal⟩ :=
    finite_log_average_germs_filter_tsupport g L Jlocal φ P q
  dsimp only at hVfull hQfull hFfull hθfull hVlocal hQlocal hFlocal hθlocal
  rw [hfilters] at hVfull hQfull hFfull hθfull
  refine ⟨?_, hQfull.trans hQlocal.symm, hFfull.trans hFlocal.symm,
    hθfull.trans hθlocal.symm⟩
  filter_upwards [hVfull, hVlocal] with x hfull hlocal
  exact hfull.trans hlocal.symm

open Classical in
/-- The same full update and fixed local update have identical coordinate
germs in a supplied chart, with exact derivatives and C^n transfer. Only the
chart's actual sourcewise continuity is used: its totalized map need not be
globally continuous. No output-target claim or inverse cancellation is used
to obtain the germ; any existing local output membership transfers by equality.
The chart can be the underlying open partial homeomorphism of the retained
normal partial diffeomorphism. -/
theorem finite_log_average_chart_germs_fixed_subfamily
    (g : SmoothRiemannianMetric I M)
    (L : (x : M) → M → TangentSpace I x)
    {α : Type*} (Jlocal Jfull : Finset α) (hsub : Jlocal ⊆ Jfull)
    (φ : α → M → ℝ) (P : α → M → M) (W : Set M)
    (homit : ∀ i ∈ Jfull, i ∉ Jlocal → ∀ q ∈ W, q ∉ tsupport (φ i))
    (Fb : OpenPartialHomeomorph E M) :
    let Vfull : (x : M) → TangentSpace I x :=
      fun x => ∑ i ∈ Jfull, φ i x • L x (P i x)
    let Vlocal : (x : M) → TangentSpace I x :=
      fun x => ∑ i ∈ Jlocal, φ i x • L x (P i x)
    let Qfull : M → M := fun x => expMap (I := I) g x (Vfull x)
    let Qlocal : M → M := fun x => expMap (I := I) g x (Vlocal x)
    let Sfull : E → E := fun w => Fb.symm (Qfull (Fb w))
    let Slocal : E → E := fun w => Fb.symm (Qlocal (Fb w))
    ∀ z ∈ Fb.source, Fb z ∈ W →
      Qfull =ᶠ[𝓝 (Fb z)] Qlocal ∧ Sfull =ᶠ[𝓝 z] Slocal ∧
        (∀ n : WithTop ℕ∞,
          ContMDiffAt I I n Qfull (Fb z) ↔ ContMDiffAt I I n Qlocal (Fb z)) ∧
        fderiv ℝ Sfull z = fderiv ℝ Slocal z ∧
        (∀ n : WithTop ℕ∞, ContDiffAt ℝ n Sfull z ↔ ContDiffAt ℝ n Slocal z) := by
  classical
  dsimp only
  intro z hz hW
  obtain ⟨_hV, hQ, _hF, _hθ⟩ :=
    finite_log_average_germs_fixed_subfamily g L Jlocal Jfull hsub φ P W homit
      (Fb z) hW
  have hS : (fun w => Fb.symm (expMap (I := I) g (Fb w)
      (∑ i ∈ Jfull, φ i (Fb w) • L (Fb w) (P i (Fb w))))) =ᶠ[𝓝 z]
      (fun w => Fb.symm (expMap (I := I) g (Fb w)
        (∑ i ∈ Jlocal, φ i (Fb w) • L (Fb w) (P i (Fb w))))) := by
    filter_upwards [(Fb.continuousAt hz).tendsto.eventually hQ] with w hw
    exact congrArg Fb.symm hw
  refine ⟨hQ, hS, ?_, hS.fderiv_eq, ?_⟩
  · intro n
    exact hQ.contMDiffAt_iff
  · intro n
    constructor
    · intro h
      exact h.congr_of_eventuallyEq hS.symm
    · intro h
      exact h.congr_of_eventuallyEq hS

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

/-! # Physical ball buffers for the same full update

A fixed coarse center filter and the original closed supports derive
the omitted zero germs without renormalizing any weight.

Source: Chow--Jiang--Naber, Chapter6,
c:reifenberg:intrinsic_full_old_mass, working revision V201.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

open Classical in
/-- Restricting to centers in a fixed closed coarse ball preserves the full
intrinsic and coordinate germs on the buffered query ball. The weights are
the same original functions, with no local normalization or replacement.
The support and query radii may be zero; the coarse radius is constrained
only by their nonnegative sum. No global chart continuity is assumed. -/
theorem finite_log_average_chart_germs_of_ball_support
    (g : SmoothRiemannianMetric I M)
    (L : (x : M) → M → TangentSpace I x)
    {α : Type*} (Jfull : Finset α) (xi : α → M) (b : M)
    (φ : α → M → ℝ) (P : α → M → M) {t r R : ℝ}
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hbuffer : t + r ≤ R)
    (hsupport : ∀ i ∈ Jfull, tsupport (φ i) ⊆ riemannianClosedBallOf g (xi i) r)
    (Fb : OpenPartialHomeomorph E M) :
    let Jlocal := Jfull.filter (fun i => xi i ∈ riemannianClosedBallOf g b R)
    let Vfull : (x : M) → TangentSpace I x :=
      fun x => ∑ i ∈ Jfull, φ i x • L x (P i x)
    let Vlocal : (x : M) → TangentSpace I x :=
      fun x => ∑ i ∈ Jlocal, φ i x • L x (P i x)
    let Qfull : M → M := fun x => expMap (I := I) g x (Vfull x)
    let Qlocal : M → M := fun x => expMap (I := I) g x (Vlocal x)
    let Sfull : E → E := fun w => Fb.symm (Qfull (Fb w))
    let Slocal : E → E := fun w => Fb.symm (Qlocal (Fb w))
    ∀ z ∈ Fb.source, Fb z ∈ riemannianClosedBallOf g b t →
      Qfull =ᶠ[𝓝 (Fb z)] Qlocal ∧ Sfull =ᶠ[𝓝 z] Slocal ∧
        (∀ n : WithTop ℕ∞,
          ContMDiffAt I I n Qfull (Fb z) ↔ ContMDiffAt I I n Qlocal (Fb z)) ∧
        fderiv ℝ Sfull z = fderiv ℝ Slocal z ∧
        (∀ n : WithTop ℕ∞, ContDiffAt ℝ n Sfull z ↔ ContDiffAt ℝ n Slocal z) := by
  classical
  let Jlocal := Jfull.filter (fun i => xi i ∈ riemannianClosedBallOf g b R)
  have hsub : Jlocal ⊆ Jfull := Finset.filter_subset _ _
  have homit (i : α) (hi : i ∈ Jfull) (hnot : i ∉ Jlocal)
      (q : M) (hq : q ∈ riemannianClosedBallOf g b t) : q ∉ tsupport (φ i) := by
    intro hactive
    apply hnot
    apply Finset.mem_filter.mpr
    refine ⟨hi, ?_⟩
    have hs : riemannianEDistOf g q (xi i) ≤ ENNReal.ofReal r := by
      rw [riemannianEDistOf_comm g q (xi i)]
      exact hsupport i hi hactive
    calc
      riemannianEDistOf g b (xi i)
          ≤ riemannianEDistOf g b q + riemannianEDistOf g q (xi i) :=
            riemannianEDistOf_triangle g b q (xi i)
      _ ≤ ENNReal.ofReal t + ENNReal.ofReal r := add_le_add hq hs
      _ = ENNReal.ofReal (t + r) := (ENNReal.ofReal_add ht hr).symm
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hbuffer
  exact finite_log_average_chart_germs_fixed_subfamily g L Jlocal Jfull hsub φ P
    (riemannianClosedBallOf g b t) homit Fb

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
