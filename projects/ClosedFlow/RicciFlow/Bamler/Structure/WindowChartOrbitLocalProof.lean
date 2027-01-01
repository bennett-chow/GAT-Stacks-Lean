/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WindowChartOrbitIsometryProof

/-! # (O-1a) the chart orbit is local and `1`-Lipschitz (job J448)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7131, 7137–7143. Target:
`WindowChartOrbitLocalStatement` (`WindowChartFlatOrbitDirectionProof.lean:209`).

`windowChartOrbitLocal` proves it: the map `(s, z) ↦ Ψ_{s eₐ}(c(Φ⁻¹ z, τ))` is continuous at
`(0, Φ b)` (joint continuity of the action, `c.isOpenEmbedding`, continuity of `Φ.symm` on
`Φ.target`) and equals `c(b, τ)` there; the image under `c` of
`(interior U ∩ Φ.source ∩ Φ⁻¹ B(Φ b, r)) × I'` is open (`U` the `localIsometry` neighbourhood of
`b`), so near `(0, Φ b)` the orbit point is `c(y, τ)` with `y` in that set. The Lipschitz bound is
`‖Φ y - Φ y'‖ = d_{g(τ)}(y, y') = d_τ(c_τ y, c_τ y') = d_τ(Ψ_{s eₐ} x, Ψ_{s' eₐ} x) ≤ |s - s'|`.

With (O-1b) (`windowChartOrbitIsometry`, J447) this gives (P-a-1) `windowChartLevelFlatSegment`
and the general-`n` headlines: the past curvature decay, headline A and κ4-Gen, unconditionally.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(O-1a) the chart orbit is local and `1`-Lipschitz** (Bamler III line 7131). -/
theorem windowChartOrbitLocal : WindowChartOrbitLocalStatement.{u} := by
  intro I F k u' Ψ hS c τ hτ hτo hτneg Φ b r hb hr hball hdist a
  have hpast : ∀ x : c.Carrier, c.toSpaceTime (x, ⟨τ, hτ⟩) ∈ pastRegularPart F :=
    fun x => ⟨⟨c, hτo.2, ⟨(x, ⟨τ, hτ⟩), rfl⟩⟩, hτneg⟩
  have hinvb : Φ.symm (Φ b) = b := Φ.toPartialEquiv.left_inv hb
  have hbt : Φ b ∈ Φ.target := Φ.toPartialEquiv.map_source hb
  -- the orbit map in chart coordinates
  set G : ℝ × EuclideanSpace ℝ (Fin c.dim) → F.SpaceTime := fun q =>
    pastSliceActionPointGen Ψ (EuclideanSpace.single a q.1) (c.toSpaceTime (Φ.symm q.2, ⟨τ, hτ⟩))
    with hG
  have hGc : ContinuousAt G (0, Φ b) := by
    have hsing : Continuous fun s : ℝ => EuclideanSpace.single a s :=
      (Isometry.of_dist_eq fun s s' => by simp).continuous
    have hsymm : ContinuousAt Φ.symm (Φ b) :=
      Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.symm.open_source.mem_nhds hbt)
    have h2 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        c.toSpaceTime (Φ.symm q.2, ⟨τ, hτ⟩)) (0, Φ b) :=
      c.isOpenEmbedding_toSpaceTime.continuous.continuousAt.comp
        ((ContinuousAt.comp (x := ((0 : ℝ), Φ b)) (f := Prod.snd) hsymm
          continuousAt_snd).prodMk continuousAt_const)
    have hH : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        (EuclideanSpace.single a q.1, c.toSpaceTime (Φ.symm q.2, ⟨τ, hτ⟩))) (0, Φ b) :=
      (hsing.comp continuous_fst).continuousAt.prodMk h2
    have hP := hS.continuousOn (EuclideanSpace.single a (0 : ℝ),
      c.toSpaceTime (Φ.symm (Φ b), ⟨τ, hτ⟩)) ⟨mem_univ _, hpast _⟩
    have := ContinuousWithinAt.comp (x := ((0 : ℝ), Φ b)) (s := univ)
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        (EuclideanSpace.single a q.1, c.toSpaceTime (Φ.symm q.2, ⟨τ, hτ⟩)))
      hP hH.continuousWithinAt fun q _ => ⟨mem_univ _, hpast _⟩
    exact (continuousWithinAt_univ _ _).1 this
  have hG0 : G (0, Φ b) = c.toSpaceTime (b, ⟨τ, hτ⟩) := by
    have h0v : EuclideanSpace.single a (0 : ℝ) = 0 := by simp
    change pastSliceActionPointGen Ψ (EuclideanSpace.single a (0 : ℝ))
      (c.toSpaceTime (Φ.symm (Φ b), ⟨τ, hτ⟩)) = _
    rw [hinvb, h0v]
    unfold pastSliceActionPointGen
    rw [hS.zero _ (hpast _)]
  -- the open target set
  obtain ⟨U, hU, hUiso⟩ := c.localIsometry ⟨τ, hτ⟩ b
  have hWo : IsOpen (interior U ∩ (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ b) r)) :=
    isOpen_interior.inter
      (Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source Metric.isOpen_ball)
  have hbW : b ∈ interior U ∩ (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ b) r) :=
    ⟨mem_interior_iff_mem_nhds.2 hU, hb, Metric.mem_ball_self hr⟩
  have hO : IsOpen (c.toSpaceTime ''
      ((interior U ∩ (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ b) r)) ×ˢ (univ : Set c.times))) :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (hWo.prod isOpen_univ)
  have hmem : G ⁻¹' (c.toSpaceTime ''
      ((interior U ∩ (Φ.source ∩ Φ ⁻¹' Metric.ball (Φ b) r)) ×ˢ (univ : Set c.times))) ∈
      𝓝 ((0 : ℝ), Φ b) := by
    refine hGc.preimage_mem_nhds (hO.mem_nhds ?_)
    rw [hG0]
    exact ⟨(b, ⟨τ, hτ⟩), ⟨hbW, mem_univ _⟩, rfl⟩
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 hmem
  -- the orbit point lies in the chart slice over the open set
  have key : ∀ z ∈ Metric.ball (Φ b) (min η r), ∀ s : ℝ, |s| < η →
      ∃ y, (y ∈ interior U ∧ y ∈ Φ.source ∧ Φ y ∈ Metric.ball (Φ b) r) ∧
        c.toSpaceTime (y, ⟨τ, hτ⟩) = pastSliceActionPointGen Ψ (EuclideanSpace.single a s)
          (c.toSpaceTime (Φ.symm z, ⟨τ, hτ⟩)) := by
    intro z hz s hs
    have hsz : (s, z) ∈ Metric.ball ((0 : ℝ), Φ b) η := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
      exact ⟨hs, (Metric.mem_ball.1 hz).trans_le (min_le_left _ _)⟩
    obtain ⟨⟨y, t'⟩, ⟨hyW, -⟩, hyt⟩ := hηsub hsz
    have ht' : t' = ⟨τ, hτ⟩ := Subtype.ext (congrArg (fun x : F.SpaceTime => (x.time : ℝ)) hyt)
    subst ht'
    exact ⟨y, hyW, hyt⟩
  refine ⟨η, min η r, hη, lt_min hη hr, min_le_right _ _, ?_⟩
  intro z hz s hs
  obtain ⟨y, ⟨hyU, hyS, hyB⟩, hy⟩ := key z hz s hs
  refine ⟨⟨y, hyS, hy⟩, ?_, ?_⟩
  · rw [windowChartOrbit_eq Ψ c hτ Φ hy]
    exact hyB
  · intro s' hs'
    obtain ⟨y', ⟨hy'U, hy'S, -⟩, hy'⟩ := key z hz s' hs'
    rw [windowChartOrbit_eq Ψ c hτ Φ hy, windowChartOrbit_eq Ψ c hτ Φ hy']
    have hsy := (c.eq_slice_of_toSpaceTime_eq (t := ⟨τ, hτ⟩) hy).2
    have hsy' := (c.eq_slice_of_toSpaceTime_eq (t := ⟨τ, hτ⟩) hy').2
    have hlip := (hS.lipschitz _ (hpast (Φ.symm z))).edist_le_mul
      (EuclideanSpace.single a s) (EuclideanSpace.single a s')
    have h3 : edist (Φ y) (Φ y') ≤ ENNReal.ofReal |s - s'| := by
      calc edist (Φ y) (Φ y') = riemannianEDistOf (c.metric τ) y y' := (hdist y hyS y' hy'S).symm
        _ = edist (c.slice ⟨τ, hτ⟩ y) (c.slice ⟨τ, hτ⟩ y') :=
          (hUiso y (interior_subset hyU) y' (interior_subset hy'U)).symm
        _ ≤ edist (EuclideanSpace.single a s) (EuclideanSpace.single a s') := by
          rw [hsy, hsy']
          refine hlip.trans ?_
          rw [ENNReal.coe_one, one_mul]
        _ = ENNReal.ofReal |s - s'| := by
          rw [edist_dist]
          simp [Real.dist_eq]
    rw [← dist_eq_norm]
    exact (edist_le_ofReal (abs_nonneg _)).1 h3

/-- **(P-a-1) `WindowChartLevelFlatSegmentStatement`**, from (O-1a) `windowChartOrbitLocal` and
(O-1b) `windowChartOrbitIsometry`. -/
theorem windowChartLevelFlatSegment : WindowChartLevelFlatSegmentStatement.{u} :=
  windowChartLevelFlatSegment_of_orbitLocal windowChartOrbitLocal

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The general-`n` past curvature decay** (`CentredPastCurvatureDecayStatementGen`). -/
theorem centredPastCurvatureDecayGen {n : ℕ} : CentredPastCurvatureDecayStatementGen.{u} E n :=
  centredPastCurvatureDecayGen_of_orbitLocal windowChartOrbitLocal

/-- **Headline A, general `n`** (`CentredPastFlatChartsStatementGen`). -/
theorem centredPastFlatChartsGen {n : ℕ} : CentredPastFlatChartsStatementGen.{u} E n :=
  centredPastFlatChartsGen_of_orbitLocal windowChartOrbitLocal

/-- **κ4-Gen** (`CentredLimitWindowLevelSurvivalStatementGen`). -/
theorem centredLimitWindowLevelSurvivalGen {n : ℕ} :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  centredLimitWindowLevelSurvivalGen_of_orbitLocal windowChartOrbitLocal

end RicciFlow.Bamler.Structure
