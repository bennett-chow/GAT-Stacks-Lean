/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConstruct
import RicciFlow.Bamler.Structure.RegularPartPartitionOfUnityProof
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable

/-! # Child 4 of the centre-of-mass construction: chartwise weights

Proves `LimitRowGlueCenterPerChartStatement E` (`LimitRowGlueCenterConstruct.lean`, child 4):
over every local atlas there are weights `lam β` whose chart reads satisfy the weight
hypotheses of G2 in every chart (`LrgccWeights`).

The weights are the proved partition of unity `regularPartPartitionOfUnity` on the open set
`S = ℛ ∩ ⋃ W_α` of the regular part `ℛ` of the limit, with the Ricci flow spacetime structure
of `IsHConcentrated.regularPartSpacetime` (`R.flow` is `H`-concentrated by the compactness bounds
of `IsLimitRowSlabLimit`), subordinate to the `W_β`, extended by `0` off `ℛ`
(`lrgcpcLam`). The chart points `c(c'⁻¹ z, σ)` with `σ` interior to the chart times are regular
points of the restricted chart `c.toRegularPartChart`, which belongs to the atlas; hence:

* smoothness: near each point of `Ω = lrstChartRegion₀ c c' W_α` the read is the smooth local
  extension `w` of the partition of unity composed with `(σ, z) ↦ (c'⁻¹ z, σ)`;
* relative support and local finiteness: they pull back from `S` along the continuous chart
  point read, through `mem_nhds_subtype`;
* the sum is `1` because the chart points over `Ω` lie in `W_α ⊆ S`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The open set `S = ℛ ∩ ⋃ β, D β` of the regular part. -/
def lrgcpcSet {ι : Type} (D : ι → Set F.SpaceTime) : Set F.regularPart :=
  Subtype.val ⁻¹' ⋃ β, D β

open scoped Classical in
/-- A family of functions on the regular part, extended by `0` to all of space-time. -/
def lrgcpcLam {ι : Type} (wt : ι → F.regularPart → ℝ) (β : ι) (x : F.SpaceTime) : ℝ :=
  if h : x ∈ F.regularPart then wt β ⟨x, h⟩ else 0

theorem lrgcpcLam_coe {ι : Type} (wt : ι → F.regularPart → ℝ) (β : ι) (y : F.regularPart) :
    lrgcpcLam wt β (y : F.SpaceTime) = wt β y := by
  simp only [lrgcpcLam, y.2, ↓reduceDIte]

/-- Chart points at times interior to the chart times are regular. -/
theorem lrgcpc_mem_regularPart (c : F.RegularChart) {σ : ℝ} (hσ : σ ∈ interior c.times)
    (h : σ ∈ c.times) (y : c.Carrier) : c.toSpaceTime (y, ⟨σ, h⟩) ∈ F.regularPart :=
  c.toSpacetimeChart_mem_regularPart
    (y, ⟨σ, h, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hσ)⟩)

/-- Interior chart times are relatively interior. -/
theorem lrgcpc_mem_openTimes (c : F.RegularChart) {σ : ℝ} (hσ : σ ∈ interior c.times) :
    σ ∈ c.openTimes :=
  ⟨interior_subset hσ, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hσ)⟩

/-- The value of a weight read at a chart time. -/
theorem lrgcpc_read_eq (w : F.SpaceTime → ℝ) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (h : q.1 ∈ c.times) :
    lrgccWeightRead w c c' q = w (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)) := by
  simp only [lrgccWeightRead, lrstChartFun, h, ↓reduceDIte]

/-- Near a point of a chart region over an open set `D`, the chart points stay in `D` and in any
given neighbourhood of the chart point. -/
theorem lrgcpc_eventually (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {D : Set F.SpaceTime}
    (hD : IsOpen D) {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hq : q ∈ lrstChartRegion₀ c c' D)
    {u : Set F.SpaceTime}
    (hu : u ∈ 𝓝 (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset hq.1⟩))) :
    ∀ᶠ q' in 𝓝 q, q'.1 ∈ interior c.times ∧ q'.2 ∈ c'.target ∧
      ∀ h : q'.1 ∈ c.times, c.toSpaceTime (c'.symm q'.2, ⟨q'.1, h⟩) ∈ u ∩ D := by
  obtain ⟨h1, h2, h3⟩ := hq
  set d := c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩) with hd
  have hO : {q' : ℝ × EuclideanSpace ℝ (Fin c.dim) | q'.1 ∈ interior c.times ∧
      q'.2 ∈ c'.target} ∈ 𝓝 q :=
    ((isOpen_interior.preimage continuous_fst).inter
      (c'.open_target.preimage continuous_snd)).mem_nhds ⟨h1, h2⟩
  have hP : ContinuousAt (lrstRead (fun x : F.SpaceTime => x) d c c') q :=
    (continuousOn_lrstRead_id c c' d).continuousAt
      (mem_of_superset hO fun q' hq' => ⟨interior_subset hq'.1, hq'.2⟩)
  have hPq : lrstRead (fun x : F.SpaceTime => x) d c c' q = d :=
    lrstRead_id_of_mem c c' d (interior_subset h1)
  have hud : u ∩ D ∈ 𝓝 (lrstRead (fun x : F.SpaceTime => x) d c c' q) := by
    rw [hPq]
    exact inter_mem hu (hD.mem_nhds (h3 _))
  filter_upwards [hO, hP.preimage_mem_nhds hud] with q' hq' hq'u
  refine ⟨hq'.1, hq'.2, fun h => ?_⟩
  have := lrstRead_id_of_mem c c' d (q := q') h
  rw [mem_preimage, this] at hq'u
  exact hq'u

variable {ι : Type} (D : ι → Set F.SpaceTime) (wt : ι → F.regularPart → ℝ)

/-- Near a point `q` of a chart region over `D α`, every point `q'` where the read of
`lrgcpcLam wt β` is nonzero gives a point of a given neighbourhood `U` (in `S`) of the chart
point of `q` where `wt β` is nonzero. -/
theorem lrgcpc_eventually_witness (hD : ∀ β, IsOpen (D β)) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (α : ι)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hq : q ∈ lrstChartRegion₀ c c' (D α))
    {U : Set (lrgcpcSet D)}
    (hU : U ∈ 𝓝 (⟨⟨c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset hq.1⟩),
      lrgcpc_mem_regularPart c hq.1 _ _⟩, mem_iUnion.2 ⟨α, hq.2.2 _⟩⟩ : lrgcpcSet D)) :
    ∀ᶠ q' in 𝓝 q, q' ∈ lrstChartRegion₀ c c' (D α) ∧
      ∀ β, lrgccWeightRead (lrgcpcLam wt β) c c' q' ≠ 0 → ∃ x ∈ U, wt β x ≠ 0 := by
  obtain ⟨u₁, hu₁, hu₁U⟩ := (mem_nhds_subtype _ _ _).1 hU
  obtain ⟨u₂, hu₂, hu₂u₁⟩ := (mem_nhds_subtype _ _ _).1 hu₁
  filter_upwards [lrgcpc_eventually c c' (hD α) hq hu₂] with q' ⟨h1, h2, h3⟩
  refine ⟨⟨h1, h2, fun h => (h3 h).2⟩, fun β hne => ?_⟩
  have h' := interior_subset h1
  have hreg := lrgcpc_mem_regularPart c h1 h' (c'.symm q'.2)
  refine ⟨⟨⟨_, hreg⟩, mem_iUnion.2 ⟨α, (h3 h').2⟩⟩, hu₁U (hu₂u₁ (h3 h').1), ?_⟩
  rw [lrgcpc_read_eq _ c c' h'] at hne
  rwa [← lrgcpcLam_coe wt β]

/-- **Chartwise weights from a partition of unity on `S = ℛ ∩ ⋃ D β`.** If `wt` is a partition
of unity on `S` of the type produced by `regularPartPartitionOfUnity` for a Ricci flow spacetime
structure on `ℛ` whose atlas contains every restricted regular chart, subordinate to the
`D β`, then the extensions `lrgcpcLam wt β` satisfy the weight hypotheses of G2 in every
chart over every `D α`. -/
theorem lrgcpc_weights (hD : ∀ β, IsOpen (D β))
    {H : NNReal} (hH : F.IsHConcentrated H) (hIo : I.OrdConnected) (hInt : I.Nontrivial)
    (hnn : ∀ β x, 0 ≤ wt β x)
    (hsupp : ∀ β, closure {x : lrgcpcSet D | wt β x ≠ 0} ⊆
      Subtype.val ⁻¹' (Subtype.val ⁻¹' D β : Set F.regularPart))
    (hlf : LocallyFinite fun β => {x : lrgcpcSet D | wt β x ≠ 0})
    (hsum : ∀ x ∈ lrgcpcSet D, ∑ᶠ β, wt β x = 1)
    (hsm : ∀ β, ∀ φ ∈ (hH.regularPartSpacetime hIo hInt).atlas, ∀ p : φ.Carrier × φ.times,
      φ.toFun p ∈ lrgcpcSet D →
      ∃ w : φ.Carrier × ℝ → ℝ, ∃ V ∈ 𝓝 (p.1, (p.2 : ℝ)),
        ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w V ∧
        ∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ V → w (q.1, q.2) = wt β (φ.toFun q))
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (α : ι) :
    (∀ β, ContDiffOn ℝ ∞ (lrgccWeightRead (lrgcpcLam wt β) c c')
      (lrstChartRegion₀ c c' (D α))) ∧
    (∀ β, ∀ q ∈ lrstChartRegion₀ c c' (D α), 0 ≤ lrgccWeightRead (lrgcpcLam wt β) c c' q) ∧
    (∀ β, lrstChartRegion₀ c c' (D α) ∩ closure (lrstChartRegion₀ c c' (D α) ∩
        Function.support (lrgccWeightRead (lrgcpcLam wt β) c c')) ⊆
      lrstChartRegion₀ c c' (D α ∩ D β)) ∧
    (∀ q ∈ lrstChartRegion₀ c c' (D α), ∃ N ∈ 𝓝 q,
      {β | (N ∩ Function.support (lrgccWeightRead (lrgcpcLam wt β) c c')).Nonempty}.Finite) ∧
    ∀ q ∈ lrstChartRegion₀ c c' (D α),
      ∑ᶠ β, lrgccWeightRead (lrgcpcLam wt β) c c' q = 1 := by
  refine ⟨fun β q hq => ?_, fun β q _ => ?_, fun β q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · -- smoothness
    obtain ⟨h1, h2, h3⟩ := hq
    have h1' := interior_subset h1
    let p : c.toRegularPartChart.Carrier × c.toRegularPartChart.times :=
      (c'.symm q.2, ⟨q.1, lrgcpc_mem_openTimes c h1⟩)
    have hpS : c.toRegularPartChart.toFun p ∈ lrgcpcSet D := mem_iUnion.2 ⟨α, h3 h1'⟩
    have hatlas : (c.toRegularPartChart : RicciFlow.Geometry.SpacetimeChart I F.regularPart
        (hH.regularPartSpacetime hIo hInt).time) ∈ (hH.regularPartSpacetime hIo hInt).atlas := by
      rw [IsHConcentrated.regularPartSpacetime_atlas]; exact ⟨c, rfl⟩
    obtain ⟨w, V, hV, hw, hag⟩ := hsm β _ hatlas p hpS
    have hw' : ContMDiffAt (M := c.Carrier × ℝ) ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun y : c.Carrier × ℝ => w y) (c'.symm q.2, q.1) := hw.contMDiffAt hV
    have hs : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm q.2 :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
        (c'.open_target.mem_nhds h2)
    have hG : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) ∞
        (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) => (c'.symm q'.2, q'.1)) q :=
      (hs.comp q contDiff_snd.contMDiff.contMDiffAt).prodMk contDiff_fst.contMDiff.contMDiffAt
    have hwG := contMDiffAt_iff_contDiffAt.mp (hw'.comp q hG)
    refine (hwG.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hO : {q' : ℝ × EuclideanSpace ℝ (Fin c.dim) | q'.1 ∈ interior c.times ∧
        q'.2 ∈ c'.target} ∈ 𝓝 q :=
      ((isOpen_interior.preimage continuous_fst).inter
        (c'.open_target.preimage continuous_snd)).mem_nhds ⟨h1, h2⟩
    filter_upwards [hO, hG.continuousAt.preimage_mem_nhds hV] with q' hq' hq'V
    rw [lrgcpc_read_eq _ c c' (interior_subset hq'.1)]
    exact (lrgcpcLam_coe wt β _).trans
      (hag (c'.symm q'.2, ⟨q'.1, lrgcpc_mem_openTimes c hq'.1⟩) hq'V).symm
  · -- nonnegativity
    unfold lrgccWeightRead lrstChartFun lrgcpcLam
    split_ifs
    · exact hnn _ _
    all_goals exact le_rfl
  · -- relative support
    obtain ⟨hqΩ, hqcl⟩ := hq
    refine ⟨hqΩ.1, hqΩ.2.1, fun h => ⟨hqΩ.2.2 h, ?_⟩⟩
    have hx : (⟨⟨c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset hqΩ.1⟩),
        lrgcpc_mem_regularPart c hqΩ.1 _ _⟩, mem_iUnion.2 ⟨α, hqΩ.2.2 _⟩⟩ : lrgcpcSet D) ∈
        closure {x : lrgcpcSet D | wt β x ≠ 0} := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨N, hN, hNp⟩ := (lrgcpc_eventually_witness D wt hD c c' α hqΩ hU).exists_mem
      obtain ⟨q', hq'N, -, hq'⟩ := mem_closure_iff_nhds.1 hqcl N hN
      obtain ⟨x, hxU, hx⟩ := (hNp q' hq'N).2 β hq'
      exact ⟨x, hxU, hx⟩
    exact hsupp β hx
  · -- local finiteness
    obtain ⟨U, hU, hfin⟩ := hlf ⟨⟨c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset hq.1⟩),
      lrgcpc_mem_regularPart c hq.1 _ _⟩, mem_iUnion.2 ⟨α, hq.2.2 _⟩⟩
    obtain ⟨N, hN, hNp⟩ := (lrgcpc_eventually_witness D wt hD c c' α hq hU).exists_mem
    refine ⟨N, hN, hfin.subset ?_⟩
    rintro β ⟨q', hq'N, hq'⟩
    obtain ⟨x, hxU, hx⟩ := (hNp q' hq'N).2 β hq'
    exact ⟨x, hx, hxU⟩
  · -- the sum
    have h' := interior_subset hq.1
    have hreg := lrgcpc_mem_regularPart c hq.1 h' (c'.symm q.2)
    rw [← hsum ⟨_, hreg⟩ (mem_iUnion.2 ⟨α, hq.2.2 h'⟩)]
    refine finsum_congr fun β => ?_
    rw [lrgcpc_read_eq _ c c' h']
    exact lrgcpcLam_coe wt β ⟨_, hreg⟩

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 4 of the centre-of-mass construction (chartwise weights), proved.** Over every local
atlas there is a family of weights whose chart reads satisfy the weight hypotheses of G2 in
every chart (`LrgccWeights`): the partition of unity `regularPartPartitionOfUnity` on
`ℛ ∩ ⋃ W_α`, subordinate to the `W_β`, extended by `0` off `ℛ`. -/
theorem limitRowGlueCenterPerChart : LimitRowGlueCenterPerChartStatement.{u} E := by
  intro _ Y Z _ φ R C hZ a M _ _ hI hIn hcompat κ _ A
  have hH := (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated
  have hIo : R.times.OrdConnected := by rw [hZ.2.1]; exact ordConnected_Iic
  have hInt : R.times.Nontrivial := by
    rw [hZ.2.1]; exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have := secondCountableTopology_regularPart_of_ordConnected (F := R.flow) hIo hInt
  have := A.countable
  have hS : IsOpen (lrgcpcSet A.dom) :=
    (isOpen_iUnion A.dom_open).preimage continuous_subtype_val
  obtain ⟨wt, hnn, hsupp, hlf, hsum, hsm⟩ := regularPartPartitionOfUnity
    (hH.regularPartSpacetime hIo hInt) (lrgcpcSet A.dom) hS inferInstance inferInstance
    (fun β => (Subtype.val ⁻¹' A.dom β : Set R.flow.regularPart))
    (fun β => (A.dom_open β).preimage continuous_subtype_val)
    (fun β => preimage_mono (subset_iUnion A.dom β)) (fun _ hx => by
      simp only [lrgcpcSet, mem_preimage, mem_iUnion] at hx ⊢; exact hx)
  refine ⟨lrgcpcLam wt, fun c c' hc' α => ?_⟩
  exact lrgcpc_weights A.dom wt A.dom_open hH hIo hInt hnn hsupp hlf hsum hsm c c' hc' α

end RicciFlow.Bamler.Structure
