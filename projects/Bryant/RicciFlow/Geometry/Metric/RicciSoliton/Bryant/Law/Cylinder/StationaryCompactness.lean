/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.NormalClockBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingTensorForm

/-! # Smooth spatial compactness of blow-downs of stationary two-tensors -/

noncomputable section
open Manifold Filter Set Asymptotics
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

private theorem time_differentiable (C : NormalEndChart g f) {r t : ℝ} (hr : 0 < r)
    (m : ℝ) (A : Two) {y : Cart} (h : (t, y) ∈ normalSpacetimeDomain C r) :
    DifferentiableAt ℝ (fun s => normalMovingForm C r m s A y) t := by
  have hpair : ContDiffAt ℝ ∞ (fun s : ℝ => (s,y)) t := contDiffAt_id.prodMk contDiffAt_const
  have hf := (normalMovingForm_contDiffOn C hr m A _ h).contDiffAt
    ((normalSpacetimeDomain_isOpen C _).mem_nhds h)
  exact (hf.comp t hpair).differentiableAt (by simp)

private theorem time_deriv_pair [SigmaCompactSpace M] (C : NormalEndChart g f) {r t m : ℝ}
    (hr : 0 < r) {A : Two} (hA : SteadyStabilityEquation g (-f) A)
    (hs : PositiveSolitonChart g f) {K : Set Cart}
    (P : PullbackGerm (normalMovingChart C r t hr) (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (m • A) K)
    {y : Cart} (hy : y ∈ P.region) (v w : Cart) :
    deriv (fun s => normalMovingForm C r m s A y) t v w =
      normalClockRhs P.metric P.tensor r y y v w := by
  let ev := (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ CartesianCovector v)
  have hd := time_differentiable C hr m A ((normalMovingChart_source_iff C hr).mp (P.inside hy))
  have hval := ev.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have he : ev ∘ (fun s => normalMovingForm C r m s A y) =
      fun s => normalMovingTensor C r m s A y v w :=
    funext fun _ => normalMovingForm_apply ..
  rw [he] at hval
  exact hval.unique (normalChart_lichnerowicz_equation C hr hs.soliton hA P ⟨y,hy⟩ v w)

private theorem eventual_bound_form {ι : Type*} {L : Filter ι} {V : ι → CartesianBilinear}
    (h : ∀ v w, ∃ B : ℝ, ∀ᶠ i in L, ‖V i v w‖ ≤ B) : ∃ B : ℝ, ∀ᶠ i in L, ‖V i‖ ≤ B := by
  apply (MovingJetBound.zero_iff (p := fun _ : ι => (0 : ℝ)) (u := fun i _ => V i)).mp
  apply MovingJetBound.bilinearForm_of_components (.of_forall fun _ => contDiffAt_const)
  exact fun v w => MovingJetBound.zero_iff.mpr (h v w)

private theorem deriv_bounds_in_germs [SigmaCompactSpace M] (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t m : ι → ℝ} {A : ι → Two} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hT : T ∈ Ioo (0 : ℝ) 1) (hY : Y ≠ 0)
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i)) (hstrip : NormalizedStripBounds L g f R m A)
    (hpos : ∀ i, 0 < R i) {K : ι → Set Cart}
    (P : ∀ i, PullbackGerm (normalMovingChart C (R i) (t i) (hpos i))
      (scaleMetric (R i)⁻¹ (inv_pos.mpr (hpos i)) g) (m i • A i) (K i))
    (hp : ∀ i, Y ∈ (P i).region) :
    ∃ B : ℝ, ∀ᶠ i in L, ‖deriv (fun s => normalMovingForm C (R i) (m i) s (A i) Y) (t i)‖ ≤ B := by
  apply eventual_bound_form
  intro v w
  have hb := normalClockRhs_isBigO_one C hc hs hrd hscalar hR ht tendsto_const_nhds hT hY
    hpos P hp hA hstrip v w
  obtain ⟨B,hB⟩ := isBigO_iff.mp hb
  refine ⟨B,hB.mono fun i hi => ?_⟩
  rw [time_deriv_pair C (hpos i) (hA i) hs (P i) (hp i) v w]
  simpa only [norm_one,mul_one] using hi

private theorem clock_derivatives_bounded [SigmaCompactSpace M] (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t m : ι → ℝ} {A : ι → Two} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hT : T ∈ Ioo (0 : ℝ) 1) (hY : Y ≠ 0)
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i)) (hstrip : NormalizedStripBounds L g f R m A) :
    ∃ B : ℝ, ∀ᶠ i in L, DifferentiableAt ℝ (fun s => normalMovingForm C (R i) (m i) s (A i) Y)
      (t i) ∧ ‖deriv (fun s => normalMovingForm C (R i) (m i) s (A i) Y) (t i)‖ ≤ B := by
  let S := {i | 0 < R i ∧ C.start < movingHeight (R i) (t i) (Real.log ‖Y‖)}
  have hS : S ∈ L := (eventually_moving_levels C hR ht tendsto_const_nhds hT.2 hY
    (a := 0) (b := 2-T) (sub_pos.mpr hT.2) (by linarith)).mono fun _ hi => ⟨hi.1,hi.2.2.1⟩
  let J := comap ((↑) : S → ι) L
  have hpos (i : S) := i.property.1
  let P (i : S) := (nonempty_pullbackGerm (normalMovingChart C (R i) (t i) (hpos i))
    (scaleMetric (R i)⁻¹ (inv_pos.mpr (hpos i)) g) (m i • A i) (isCompact_singleton (x := Y))
    (singleton_subset_iff.mpr (mem_normalMovingChart C (hpos i) hY i.property.2))).some
  have hP (i : S) : Y ∈ (P i).region := (P i).covers (mem_singleton _)
  let F i s := normalMovingForm C (R i) (m i) s (A i) Y
  have hd (i : S) : DifferentiableAt ℝ (F i.val) (t i) :=
    time_differentiable C (hpos i) (m i) (A i) ⟨hY,i.property.2⟩
  have hcoe : Tendsto ((↑) : S → ι) J L := tendsto_comap
  obtain ⟨B,hB⟩ := deriv_bounds_in_germs C hs hc hrd hscalar (L := J) (R := R ∘ Subtype.val)
    (m := m ∘ Subtype.val) (t := t ∘ Subtype.val) (A := A ∘ Subtype.val)
    (hR.comp hcoe) (ht.comp hcoe) hT hY (fun i : S => hA i) (hstrip.comp hcoe) hpos
    (K := fun _ => {Y}) P hP
  have hval : ∀ᶠ i : S in comap ((↑) : S → ι) L, ‖deriv (F i.val) (t i.val)‖ ≤ B := hB
  refine ⟨B,?_⟩
  filter_upwards [hS,eventually_comap.mp hval] with i hi hi'
  exact ⟨hd ⟨i,hi⟩,hi' ⟨i,hi⟩ rfl⟩

/-- From intrinsic bounds on potential strips, obtain a single subsequence
for the complete bilinear tensor and every spatial derivative at every
interior spacetime point. Values, times and spatial points may all move. -/
theorem exists_normalMovingForm_smooth_limit [SigmaCompactSpace M] (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit)
    (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {R m : ℕ → ℝ} {A : ℕ → Two} (hR : Tendsto R atTop atTop) (hpos : ∀ i, 0 < R i)
    (hA : ∀ i, SteadyStabilityEquation g (-f) (A i))
    (hstrip : NormalizedStripBounds atTop g f R m A) :
    ∃ (φ : ℕ → ℕ) (U : ℝ → Cart → CartesianBilinear), StrictMono φ ∧
      (∀ t, ContDiffOn ℝ ∞ (U t) {x | (t,x) ∈ polarSpacetime}) ∧
      (∀ p ∈ polarSpacetime, Tendsto (fun q : ℕ × (ℝ × Cart) =>
        normalMovingForm C (R (φ q.1)) (m (φ q.1)) q.2.1 (A (φ q.1)) q.2.2)
          (atTop ×ˢ 𝓝 p) (𝓝 (U p.1 p.2))) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × Cart => iteratedFDeriv ℝ k (U p.1) p.2) polarSpacetime ∧
        ∀ p ∈ polarSpacetime, Tendsto (fun q : ℕ × (ℝ × Cart) =>
          iteratedFDeriv ℝ k (normalMovingForm C (R (φ q.1)) (m (φ q.1)) q.2.1 (A (φ q.1))) q.2.2)
            (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ k (U p.1) p.2)) := by
  apply exists_spatial_jet_subsequence_on_exhausting_domains polarSpacetime_isOpen
    (fun n => normalSpacetimeDomain C (R n)) (fun n => normalSpacetimeDomain_isOpen C _)
    (fun i t => normalMovingForm C (R i) (m i) t (A i))
    (fun i => normalMovingForm_contDiffOn C (hpos i) _ _)
  · intro K hK hKD
    exact eventually_subset_normalSpacetimeDomain C hR hK fun p hp =>
      ⟨(hKD hp).1.2,(hKD hp).2⟩
  · exact normalMovingForm_compact_jet_bounds C hs hc hrd ha hscalar hR hA hstrip
  · apply timeEquicontinuousValues_of_deriv_bound
    intro p hp
    exact clock_derivatives_bounded C hs hc hrd hscalar (hR.comp tendsto_fst) tendsto_snd hp.1 hp.2
      (fun q => hA q.1) (hstrip.comp tendsto_fst)

end BryantLaw
