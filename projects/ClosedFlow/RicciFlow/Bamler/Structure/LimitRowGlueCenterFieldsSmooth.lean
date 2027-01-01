/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsAssembly
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsStaticTransition

/-! # Smoothness of the glued maps

Proves `LimitRowGlueCenterFieldsSmoothStatement E` (`LimitRowGlueCenterFields.lean`).

*Proof.* Every `x₀ ∈ W_α` is the chart point of the centre of a chart ball `B` of a regular
chart `(c₁, c₁')` at interior chart times, with closed ball over `W_α` and image `V` a
neighbourhood of `x₀`. For large `k`, on `B`, `Θ^α_k ∘ P₁ = P₁ ∘ (σ, Θ^{α,c₁,c₁'}_k)`
(chart identity), the centre is smooth and close to `Prod.snd`, and the read of `ψ^α_k` through
`(c₁, c₁')` is smooth near the image of `B`; so `ψ^α_k ∘ Θ^α_k ∘ P₁` is smooth on `B`. Read
through any regular chart `c`, at any point over `V`, it is the composite of this map with the
slice transition of `c` and `c₁` (`RegularChart.exists_sliceTransition_isometry`), or, at
interior times, with the static transition (`regularChart_static_transition`). The threshold
on `k` does not depend on `c`. Finitely many `V` cover a compact `K ⊆ W_α`, and there
`ψ_k = ψ^α_k ∘ Θ^α_k` for large `k`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Chart reads -/

section ChartRead

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The space-time read at a chart time. -/
private theorem lrgcfs_read_of_mem {N : Type*} (ψ : F.SpaceTime → N) (d : N)
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (h : q.1 ∈ c.times) :
    lrstRead ψ d c c' q = ψ (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)) := by
  simp only [lrstRead, lrstSliceRead, h, ↓reduceDIte]

/-- The chart region over an open set of space-time is open. -/
private theorem lrgcfs_isOpen_region (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

/-- The chart point read maps open sets of interior chart times times the chart target to open
sets of space-time. -/
private theorem lrgcfs_isOpen_image (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (d : F.SpaceTime)
    {V : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hV : IsOpen V)
    (hVO : V ⊆ interior c.times ×ˢ c'.target) :
    IsOpen (lrstRead (fun x : F.SpaceTime => x) d c c' '' V) := by
  set V' : Set (c.Carrier × c.times) := {p | p.1 ∈ c'.source ∧ ((p.2 : ℝ), c' p.1) ∈ V}
  have hV' : IsOpen V' := by
    have hcont : ContinuousOn (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1))
        {p | p.1 ∈ c'.source} :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
        (c'.continuousOn.comp continuous_fst.continuousOn fun _ hp => hp)
    exact hcont.isOpen_inter_preimage (c'.open_source.preimage continuous_fst) hV
  have heq : lrstRead (fun x : F.SpaceTime => x) d c c' '' V = c.toSpaceTime '' V' := by
    ext y
    constructor
    · rintro ⟨q, hqV, rfl⟩
      have hq := hVO hqV
      refine ⟨(c'.symm q.2, ⟨q.1, interior_subset hq.1⟩), ⟨c'.map_target hq.2, ?_⟩, ?_⟩
      · simp only [c'.right_inv hq.2]
        exact hqV
      · exact (lrstRead_id_of_mem c c' d (interior_subset hq.1)).symm
    · rintro ⟨p, ⟨hps, hpV⟩, rfl⟩
      refine ⟨((p.2 : ℝ), c' p.1), hpV, ?_⟩
      rw [lrstRead_id_of_mem c c' d p.2.2]
      simp only [c'.left_inv hps]
  rw [heq]
  exact c.isOpenEmbedding_toSpaceTime.isOpenMap V' hV'

/-- The chart point read of a compact set of the chart region over `S` is compact and lies in
`S`. -/
private theorem lrgcfs_image (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (d : F.SpaceTime)
    {S : Set F.SpaceTime} {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hQ : IsCompact Q)
    (hQS : Q ⊆ lrstChartRegion₀ c c' S) :
    IsCompact (lrstRead (fun x : F.SpaceTime => x) d c c' '' Q) ∧
      lrstRead (fun x : F.SpaceTime => x) d c c' '' Q ⊆ S := by
  refine ⟨hQ.image_of_continuousOn ((continuousOn_lrstRead_id c c' d).mono fun q hq =>
    ⟨interior_subset (hQS hq).1, (hQS hq).2.1⟩), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact ((mem_lrstChartRegion₀_iff c c' d S q).1 (hQS hq)).2.2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {N : Type*}
  [TopologicalSpace N] [ChartedSpace E' N]

/-- **Slice reads through a slice transition.** If `H ∘ P₁` is smooth at `(s, w₀)` for a chart
`(c₁, c₁')`, then the slice read `y ↦ H(c(y, s))` through any regular chart `c` is smooth at a
point `y₀` with `c(y₀, s) = P₁(s, w₀)`. -/
private theorem lrgcfs_slice_at (c c₁ : F.RegularChart)
    {c₁' : OpenPartialHomeomorph c₁.Carrier (EuclideanSpace ℝ (Fin c₁.dim))}
    (hc₁' : c₁' ∈ atlas (EuclideanSpace ℝ (Fin c₁.dim)) c₁.Carrier) (d : F.SpaceTime)
    (H : F.SpaceTime → N) {s : ℝ} {w₀ : EuclideanSpace ℝ (Fin c₁.dim)}
    (hH : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c₁.dim)) 𝓘(ℝ, E') ∞
      (fun p => H (lrstRead (fun x : F.SpaceTime => x) d c₁ c₁' p)) (s, w₀))
    (hs : s ∈ c.times) (hs₁ : s ∈ c₁.times) (hw₀ : w₀ ∈ c₁'.target) {y₀ : c.Carrier}
    (hy₀ : c.toSpaceTime (y₀, ⟨s, hs⟩) = c₁.toSpaceTime (c₁'.symm w₀, ⟨s, hs₁⟩)) :
    ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, E') ∞ (fun y => H (c.toSpaceTime (y, ⟨s, hs⟩))) y₀ := by
  obtain ⟨-, χ, U, hU, hy₀U, hχy, hχ, hχd, -⟩ :=
    RegularChart.exists_sliceTransition_isometry c c₁ hs hs₁ hy₀
  have hχc : ContMDiffAt (𝓡 c.dim) (𝓡 c₁.dim) ∞ χ y₀ := (hχd ⟨y₀, hy₀U⟩).contMDiffAt
  have hsrc : χ y₀ ∈ c₁'.source := by
    rw [hχy]
    exact c₁'.map_target hw₀
  have hc₁'c : ContMDiffAt (𝓡 c₁.dim) (𝓡 c₁.dim) ∞ c₁' (χ y₀) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₁') hsrc
  have hg : ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c₁.dim)) ∞
      (fun y => (s, c₁' (χ y))) y₀ :=
    contMDiffAt_const.prodMk_space (hc₁'c.comp y₀ hχc)
  have hgy : (fun y => (s, c₁' (χ y))) y₀ = (s, w₀) := by
    simp only [hχy, c₁'.right_inv hw₀]
  refine (hH.comp_of_eq hg hgy).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ U ∧ χ y ∈ c₁'.source :=
    Filter.Eventually.and (hU.mem_nhds hy₀U)
      (hχc.continuousAt.preimage_mem_nhds (c₁'.open_source.mem_nhds hsrc))
  filter_upwards [hev] with y hy
  rw [Function.comp_apply, lrstRead_id_of_mem c₁ c₁' d (q := (s, c₁' (χ y))) hs₁]
  simp only [c₁'.left_inv hy.2]
  rw [hχ y hy.1]

/-- **Joint reads through a static transition.** If `H ∘ P₁` is smooth at `(σ, w₀)` for a chart
`(c₁, c₁')` at an interior time, then the joint read of `H` through any chart `(c, c')` at an
interior time is smooth at a point `(σ, z₀)` with `P(σ, z₀) = P₁(σ, w₀)`. -/
private theorem lrgcfs_joint_at (hTI : F.TransitionsTimeIndependent) (c c₁ : F.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {c₁' : OpenPartialHomeomorph c₁.Carrier (EuclideanSpace ℝ (Fin c₁.dim))}
    (hc₁' : c₁' ∈ atlas (EuclideanSpace ℝ (Fin c₁.dim)) c₁.Carrier) (d : F.SpaceTime)
    (H : F.SpaceTime → N) (e : N) {σ : ℝ} {w₀ : EuclideanSpace ℝ (Fin c₁.dim)}
    (hH : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c₁.dim)) 𝓘(ℝ, E') ∞
      (fun p => H (lrstRead (fun x : F.SpaceTime => x) d c₁ c₁' p)) (σ, w₀))
    (hσ : σ ∈ interior c.times) (hσ₁ : σ ∈ interior c₁.times) (hw₀ : w₀ ∈ c₁'.target)
    {z₀ : EuclideanSpace ℝ (Fin c.dim)} (hz₀ : z₀ ∈ c'.target)
    (hx : c.toSpaceTime (c'.symm z₀, ⟨σ, interior_subset hσ⟩) =
      c₁.toSpaceTime (c₁'.symm w₀, ⟨σ, interior_subset hσ₁⟩)) :
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E') ∞ (lrstRead H e c c')
      (σ, z₀) := by
  obtain ⟨-, χ, U, O, hU, hyU, hχy, hO, hσO, hOc, hOc₁, hχd, hχ, -⟩ :=
    regularChart_static_transition hTI c c₁ hσ hσ₁ hx
  have hχc : ContMDiffAt (𝓡 c.dim) (𝓡 c₁.dim) ∞ χ (c'.symm z₀) := (hχd ⟨_, hyU⟩).contMDiffAt
  have hsrc : χ (c'.symm z₀) ∈ c₁'.source := by
    rw [hχy]
    exact c₁'.map_target hw₀
  have hc₁'c : ContMDiffAt (𝓡 c₁.dim) (𝓡 c₁.dim) ∞ c₁' (χ (c'.symm z₀)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₁') hsrc
  have hc'c : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm z₀ :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc') hz₀
  have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) (𝓡 c.dim) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => c'.symm q.2) (σ, z₀) :=
    hc'c.comp (σ, z₀) (contMDiffAt_iff_contDiffAt.2 contDiffAt_snd)
  have hfst : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => q.1) (σ, z₀) :=
    contMDiffAt_iff_contDiffAt.2 contDiffAt_fst
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c₁.dim)) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c₁' (χ (c'.symm q.2)))) (σ, z₀) :=
    hfst.prodMk_space (hc₁'c.comp (σ, z₀) (hχc.comp (σ, z₀) hsnd))
  have hgy : (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c₁' (χ (c'.symm q.2))))
      (σ, z₀) = (σ, w₀) := by
    simp only [hχy, c₁'.right_inv hw₀]
  refine (hH.comp_of_eq hg hgy).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin c.dim) in 𝓝 (σ, z₀),
      q.1 ∈ O ∧ c'.symm q.2 ∈ U ∩ χ ⁻¹' c₁'.source :=
    Filter.Eventually.and (continuous_fst.continuousAt.preimage_mem_nhds (hO.mem_nhds hσO))
      (hsnd.continuousAt.preimage_mem_nhds (inter_mem (hU.mem_nhds hyU)
        (hχc.continuousAt.preimage_mem_nhds (c₁'.open_source.mem_nhds hsrc))))
  filter_upwards [hev] with q hq
  rw [Function.comp_apply, lrstRead_id_of_mem c₁ c₁' d (q := (q.1, c₁' (χ (c'.symm q.2))))
    (hOc₁ hq.1), lrgcfs_read_of_mem H e c c' (hOc hq.1)]
  simp only [c₁'.left_inv hq.2.2]
  rw [hχ _ hq.2.1 q.1 hq.1 (hOc hq.1) (hOc₁ hq.1)]

end ChartRead

/-- Order-`0` consequence of `C^∞` convergence to `Prod.snd`. -/
private theorem lrgcfs_norm_sub_le {d : ℕ}
    {Θ : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (h : MapCInfConvergenceOnCompacts U Θ Prod.snd)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hQ : IsCompact Q) (hQU : Q ⊆ U) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ q ∈ Q, ‖Θ k q - q.2‖ ≤ ε := by
  obtain ⟨k0, hk0⟩ := h Q hQ hQU 0 ε hε
  refine eventually_atTop.2 ⟨k0, fun k hk q hq => ?_⟩
  have h0 := hk0 k hk 0 le_rfl q hq
  simpa only [mapDerivNorm, norm_iteratedFDeriv_zero] using h0

/-! ## Local smoothness -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Local

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- **Chart balls at points of `ℛ*`.** A point `x ∈ ℛ* ∩ S` (`S` open) is the chart point of the
centre `q₀` of a ball of chart coordinates at interior chart times, whose closed ball lies over
`S` and whose image is a neighbourhood of `x`. -/
private theorem lrgcfs_local_chart (hR₀ : R.times = Iic 0)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {x : R.flow.SpaceTime} (hx : x ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    {S : Set R.flow.SpaceTime} (hSo : IsOpen S) (hxS : x ∈ S) :
    ∃ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
      (_ : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
      (q₀ : ℝ × EuclideanSpace ℝ (Fin c.dim)) (r : ℝ), 0 < r ∧
      Metric.closedBall q₀ r ⊆ lrstChartRegion₀ c c' S ∧
      lrstRead (fun y => y) x c c' '' Metric.ball q₀ r ∈ 𝓝 x := by
  have hreg := limitRowStar_subset_regularPart hR₀ hS hI hIn hcompat hx
  obtain ⟨c, hct, ⟨⟨y, t⟩, hyt⟩⟩ := hreg
  obtain ⟨⟨-, htime⟩, -⟩ := hx
  have htx : (t : ℝ) = x.time := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hyt
  have hRn : R.times ∈ 𝓝 (x.time : ℝ) :=
    Filter.mem_of_superset (Iic_mem_nhds htime) fun s hs => by rw [hR₀]; exact hs
  have hint : (t : ℝ) ∈ interior c.times := by
    rw [htx]
    rw [nhdsWithin_eq_nhds.2 hRn] at hct
    exact mem_interior_iff_mem_nhds.2 hct
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) y
  set P := lrstRead (fun y : R.flow.SpaceTime => y) x c c' with hPdef
  set q₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) := ((t : ℝ), c' y)
  have hO : IsOpen (interior c.times ×ˢ c'.target) := isOpen_interior.prod c'.open_target
  have hq₀O : q₀ ∈ interior c.times ×ˢ c'.target := ⟨hint, mem_chart_target _ y⟩
  have hPq₀ : P q₀ = x := by
    rw [hPdef, lrstRead_id_of_mem c c' x (q := q₀) t.2]
    simp only [q₀, c'.left_inv (mem_chart_source _ y)]
    exact hyt
  have hPc : ContinuousOn P (interior c.times ×ˢ c'.target) :=
    (continuousOn_lrstRead_id c c' x).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
  have hG := hPc.isOpen_inter_preimage hO hSo
  have hq₀G : q₀ ∈ (interior c.times ×ˢ c'.target) ∩ P ⁻¹' S :=
    ⟨hq₀O, by rw [mem_preimage, hPq₀]; exact hxS⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG q₀ hq₀G
  have hsub : Metric.closedBall q₀ (ε / 2) ⊆ (interior c.times ×ˢ c'.target) ∩ P ⁻¹' S :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  refine ⟨c, c', chart_mem_atlas _ y, q₀, ε / 2, by positivity, fun q hq => ?_, ?_⟩
  · have h := hsub hq
    exact (mem_lrstChartRegion₀_iff c c' x S q).2 ⟨h.1.1, h.1.2, h.2⟩
  · have hVO : Metric.ball q₀ (ε / 2) ⊆ interior c.times ×ˢ c'.target := fun q hq =>
      (hsub (Metric.ball_subset_closedBall hq)).1
    refine (lrgcfs_isOpen_image c c' x Metric.isOpen_ball hVO).mem_nhds ?_
    exact ⟨q₀, Metric.mem_ball_self (by positivity), hPq₀⟩

/-- **Smoothness at a chart ball.** Every `x ∈ W_α` is the chart point of an open set `B` of
chart coordinates at interior chart times of a chart `(c₁, c₁')`, with image a neighbourhood
of `x`, on which `ψ^α_k ∘ Θ^α_k ∘ P₁` is smooth for large `k`. -/
private theorem lrgcfs_core (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)}
    (hΘ : LrgcfThetaGood A Θ) {rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime}
    (hid : LrgcfChartIdentity A Θ rp) (α : A.ι) {x : R.flow.SpaceTime} (hx : x ∈ A.dom α) :
    ∃ (c₁ : R.flow.RegularChart)
      (c₁' : OpenPartialHomeomorph c₁.Carrier (EuclideanSpace ℝ (Fin c₁.dim)))
      (_ : c₁' ∈ atlas (EuclideanSpace ℝ (Fin c₁.dim)) c₁.Carrier)
      (B : Set (ℝ × EuclideanSpace ℝ (Fin c₁.dim))),
      (∀ p ∈ B, p.1 ∈ interior c₁.times ∧ p.2 ∈ c₁'.target) ∧
      lrstRead (fun y => y) x c₁ c₁' '' B ∈ 𝓝 x ∧
      ∀ᶠ k in atTop, ∀ p ∈ B, ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c₁.dim)) 𝓘(ℝ, E) ∞
        (fun p => A.map α k (rp α k (lrstRead (fun y => y) x c₁ c₁' p))) p := by
  obtain ⟨c₁, c₁', hc₁', q₀, r, -, hb, hn⟩ :=
    lrgcfs_local_chart hR hS (A.dom_subset α hx) (A.dom_open α) hx
  have hbc := isCompact_closedBall q₀ r
  obtain ⟨δ, hδ, hδU⟩ :=
    hbc.exists_cthickening_subset_open (lrgcfs_isOpen_region c₁ c₁' (A.dom_open α)) hb
  obtain ⟨hK₂c, hK₂W⟩ := lrgcfs_image c₁ c₁' x hbc.cthickening hδU
  have hsub : Metric.thickening δ (Metric.closedBall q₀ r) ⊆ lrstChartRegion₀ c₁ c₁'
      (lrstRead (fun y : R.flow.SpaceTime => y) x c₁ c₁' ''
        Metric.cthickening δ (Metric.closedBall q₀ r)) := by
    intro q hq
    have hq' := Metric.thickening_subset_cthickening δ _ hq
    have hU := hδU hq'
    refine ⟨hU.1, hU.2.1, fun h => ?_⟩
    rw [← lrstRead_id_of_mem c₁ c₁' x h]
    exact mem_image_of_mem _ hq'
  refine ⟨c₁, c₁', hc₁', Metric.ball q₀ r, fun p hp => ?_, hn, ?_⟩
  · have h := hb (Metric.ball_subset_closedBall hp)
    exact ⟨h.1, h.2.1⟩
  filter_upwards [hΘ.1 α c₁ c₁' hc₁' _ hb hbc, hid α c₁ c₁' hc₁' _ hb hbc,
    lrgcfs_norm_sub_le (hΘ.2.1 α c₁ c₁' hc₁') hbc hb (half_pos hδ),
    A.eventually_joint_smooth α _ hK₂c hK₂W] with k h1 h2 h3 h4
  intro p hp
  have hp' := Metric.ball_subset_closedBall hp
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c₁.dim))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c₁.dim)) ∞
      (fun p => (p.1, Θ α c₁ c₁' hc₁' k p)) p :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_fst.prodMk (h1 p hp'))
  have hfp : (p.1, Θ α c₁ c₁' hc₁' k p) ∈ Metric.thickening δ (Metric.closedBall q₀ r) := by
    refine Metric.mem_thickening_iff.2 ⟨p, hp', ?_⟩
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_lt hδ (by linarith [h3 p hp'])
  have hG : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c₁.dim)) 𝓘(ℝ, E) ∞
      (lrstRead (A.map α k) (Z (φ (κ k))).p c₁ c₁') (p.1, Θ α c₁ c₁' hc₁' k p) :=
    (h4 c₁ c₁' hc₁').contMDiffAt
      (Filter.mem_of_superset (Metric.isOpen_thickening.mem_nhds hfp) hsub)
  refine (hG.comp p hf).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hp] with p' hp''
  have hm := Metric.ball_subset_closedBall hp''
  have ht : p'.1 ∈ c₁.times := interior_subset (hb hm).1
  rw [Function.comp_apply, lrstRead_id_of_mem c₁ c₁' x ht, h2 p' hm ht,
    lrgcfs_read_of_mem (A.map α k) _ c₁ c₁' (q := (p'.1, Θ α c₁ c₁' hc₁' k p')) ht]

/-- The local smoothness of `ψ^α_k ∘ Θ^α_k` at a point `x`: its slice reads through every
regular chart at every chart time, and its joint reads through every chart at interior chart
times, are smooth at the points over `x`. -/
private def LrgcfsGood (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime) (α : A.ι) (k : ℕ)
    (x : R.flow.SpaceTime) : Prop :=
  (∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times) (y : c.Carrier),
    c.toSpaceTime (y, ⟨s, hs⟩) = x →
    ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (fun y => A.map α k (rp α k (c.toSpaceTime (y, ⟨s, hs⟩)))) y) ∧
  ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ (σ : ℝ) (z : EuclideanSpace ℝ (Fin c.dim)) (hσ : σ ∈ interior c.times),
    z ∈ c'.target → c.toSpaceTime (c'.symm z, ⟨σ, interior_subset hσ⟩) = x →
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
      (lrstRead (fun y => A.map α k (rp α k y)) (Z (φ (κ k))).p c c') (σ, z)

/-- **Local smoothness near a point of `W_α`**, for large `k`, uniformly over the charts. -/
private theorem lrgcfs_point (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (hTI : R.flow.TransitionsTimeIndependent)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)}
    (hΘ : LrgcfThetaGood A Θ) {rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime}
    (hid : LrgcfChartIdentity A Θ rp) (α : A.ι) {x₀ : R.flow.SpaceTime}
    (hx₀ : x₀ ∈ A.dom α) :
    ∃ V ∈ 𝓝 x₀, ∀ᶠ k in atTop, ∀ x ∈ V, LrgcfsGood A rp α k x := by
  obtain ⟨c₁, c₁', hc₁', B, hB, hn, hev⟩ := lrgcfs_core A hS hΘ hid α hx₀
  refine ⟨_, hn, ?_⟩
  filter_upwards [hev] with k hk
  rintro _ ⟨⟨σ₁, w₀⟩, hpB, rfl⟩
  obtain ⟨hσ₁, hw₀⟩ := hB _ hpB
  have hP := lrstRead_id_of_mem c₁ c₁' x₀ (q := (σ₁, w₀)) (interior_subset hσ₁)
  have hH := hk _ hpB
  refine ⟨fun c s hs y hy => ?_, fun c c' hc' σ z hσ hz hx => ?_⟩
  · rw [hP] at hy
    have hts : s = σ₁ := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hy
    subst hts
    exact lrgcfs_slice_at c c₁ hc₁' x₀ (fun y => A.map α k (rp α k y)) hH hs
      (interior_subset hσ₁) hw₀ hy
  · rw [hP] at hx
    have hts : σ = σ₁ := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hx
    subst hts
    exact lrgcfs_joint_at hTI c c₁ hc' hc₁' x₀ (fun y => A.map α k (rp α k y)) _ hH hσ hσ₁
      hw₀ hz hx

end Local

/-! ## Smoothness of the glued maps -/

/-- **Smoothness of the glued maps** (`LimitRowGlueCenterFieldsSmoothStatement`). -/
theorem limitRowGlueCenterFieldsSmooth : LimitRowGlueCenterFieldsSmoothStatement.{u} E := by
  intro _ Y Z _ φ R C hZ a M _ hS hI hIn hcompat κ _ A Θ hΘ rp _ hid _ map hmap
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have key : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
      ∀ᶠ k in atTop, ∀ x ∈ K, map k x = A.map α k (rp α k x) ∧ LrgcfsGood A rp α k x := by
    intro α K hK hKW
    obtain ⟨K', -, -, hK'⟩ := hmap α K hK hKW
    choose V hV hVev using fun x (hx : x ∈ K) => lrgcfs_point A hTI hS hΘ hid α (hKW hx)
    obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' V hV
    filter_upwards [hK', (eventually_all_finset t).2 fun i _ => hVev i.1 i.2] with k hk1 hk2
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨(hk1 x hx).2, hk2 i hi x hxi⟩
  refine ⟨fun α K hK hKW => ?_, fun α K hK hKW => ?_⟩
  · filter_upwards [key α K hK hKW] with k hk
    intro c s hs y hy
    obtain ⟨heq, hg, -⟩ := hk _ hy
    exact (hg c s hs y rfl).contMDiffWithinAt.congr (fun y' hy' => (hk _ hy').1) heq
  · filter_upwards [key α K hK hKW] with k hk
    intro c c' hc' q hq
    have h1 : q.1 ∈ c.times := interior_subset hq.1
    obtain ⟨heq, -, hg⟩ := hk _ (hq.2.2 h1)
    refine (hg c c' hc' q.1 q.2 hq.1 hq.2.1 rfl).contMDiffWithinAt.congr (fun q' hq' => ?_) ?_
    · have h1' : q'.1 ∈ c.times := interior_subset hq'.1
      rw [lrgcfs_read_of_mem _ _ c c' h1', lrgcfs_read_of_mem _ _ c c' h1']
      exact (hk _ (hq'.2.2 h1')).1
    · rw [lrgcfs_read_of_mem _ _ c c' h1, lrgcfs_read_of_mem _ _ c c' h1]
      exact heq

end RicciFlow.Bamler.Structure
