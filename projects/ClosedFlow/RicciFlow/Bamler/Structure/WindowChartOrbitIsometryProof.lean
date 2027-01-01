/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WindowChartFlatOrbitDirectionProof
import RicciFlow.Bamler.Structure.CurvatureDecayGenAssembly

/-! # (O-1b) the chart orbit map is a local isometry (job J447)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131 (`Ψ_v` acts by isometries of the
time slices). Target: `WindowChartOrbitIsometryStatement`
(`WindowChartFlatOrbitDirectionProof.lean:242`).

*Proof.* Let `v = s eₐ` and `A(x) = Ψ_v(c(x, τ))`. `A` is continuous (`continuousOn` of the
action, `c(x, τ) ∈ ℛ_{<-1/2}`). The field `chart` at `(c, v)` gives `c'` and `f` with
`c'(f x, τ) = A(x)` and `d_{g'(τ)}(f x, f x') = d_{g(τ)}(x, x')`; `f` is continuous at `b`
since `c'.toSpaceTime` is an embedding. Let `U ∋ y₀`, `U' ∋ f b` be the `localIsometry`
neighbourhoods of `c`, `c'` at time `τ`. The set `c.toSpaceTime '' ((interior U ∩ Φ.source) ×
univ)` is open and contains `A(b) = c(y₀, τ)`. For `z` near `Φ b` and `x = Φ⁻¹ z`: `A(x) = c(y, τ)`
with `y ∈ U ∩ Φ.source`, `f x ∈ U'`, `o_s(z) = Φ y`, `o_s(Φ b) = Φ y₀`, and
`|Φ y - Φ y₀| = d_{g(τ)}(y, y₀) = d_τ(A x, A b) = d_{g'(τ)}(f x, f b) = d_{g(τ)}(x, b)
= |z - Φ b|`.

Then (P-a-1) and the general-`n` headlines (curvature decay, headline A, κ4-Gen) over (O-1a)
alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(O-1b) the chart orbit map is a local isometry** (Bamler III line 7131). -/
theorem windowChartOrbitIsometry : WindowChartOrbitIsometryStatement.{u} := by
  intro I F k u' Ψ hS c τ hτ hτo hτneg Φ b hb hdist a s hy
  obtain ⟨y₀, hy₀S, hy₀⟩ := hy
  have hpast : ∀ x : c.Carrier, c.toSpaceTime (x, ⟨τ, hτ⟩) ∈ pastRegularPart F :=
    fun x => ⟨⟨c, hτo.2, ⟨(x, ⟨τ, hτ⟩), rfl⟩⟩, hτneg⟩
  -- the orbit map in space-time is continuous
  have hAc : Continuous fun x : c.Carrier =>
      pastSliceActionPointGen Ψ (EuclideanSpace.single a s) (c.toSpaceTime (x, ⟨τ, hτ⟩)) := by
    have h1 : Continuous fun x : c.Carrier =>
        (EuclideanSpace.single a s, c.toSpaceTime (x, ⟨τ, hτ⟩)) :=
      continuous_const.prodMk (c.isOpenEmbedding_toSpaceTime.continuous.comp
        (continuous_id.prodMk continuous_const))
    exact hS.continuousOn.comp_continuous h1 (fun x => ⟨mem_univ _, hpast x⟩)
  -- the second chart
  obtain ⟨c', f, hsub, hmap, hfiso⟩ := hS.chart c (EuclideanSpace.single a s)
  have hτ' : τ ∈ c'.times := hsub ⟨hτo, hτneg⟩
  have hfA : ∀ x : c.Carrier, c'.toSpaceTime (f x, ⟨τ, hτ'⟩) =
      pastSliceActionPointGen Ψ (EuclideanSpace.single a s) (c.toSpaceTime (x, ⟨τ, hτ⟩)) := by
    intro x
    obtain ⟨_, hx⟩ := hmap x ⟨τ, hτ⟩ hτo hτneg
    exact hx
  have hfc : ContinuousAt f b := by
    have hG : ContinuousAt (fun x => (f x, (⟨τ, hτ'⟩ : c'.times))) b := by
      rw [c'.isOpenEmbedding_toSpaceTime.isInducing.continuousAt_iff]
      have heq : (c'.toSpaceTime ∘ fun x => (f x, (⟨τ, hτ'⟩ : c'.times))) =
          fun x : c.Carrier => pastSliceActionPointGen Ψ (EuclideanSpace.single a s)
            (c.toSpaceTime (x, ⟨τ, hτ⟩)) := funext hfA
      rw [heq]
      exact hAc.continuousAt
    exact hG.fst
  -- local isometry neighbourhoods
  obtain ⟨U, hU, hUiso⟩ := c.localIsometry ⟨τ, hτ⟩ y₀
  obtain ⟨U', hU', hU'iso⟩ := c'.localIsometry ⟨τ, hτ'⟩ (f b)
  have hWo : IsOpen (c.toSpaceTime '' ((interior U ∩ Φ.source) ×ˢ univ)) :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _
      ((isOpen_interior.inter Φ.open_source).prod isOpen_univ)
  have hAb : pastSliceActionPointGen Ψ (EuclideanSpace.single a s) (c.toSpaceTime (b, ⟨τ, hτ⟩)) ∈
      c.toSpaceTime '' ((interior U ∩ Φ.source) ×ˢ univ) :=
    ⟨(y₀, ⟨τ, hτ⟩), ⟨⟨mem_interior_iff_mem_nhds.2 hU, hy₀S⟩, mem_univ _⟩, hy₀⟩
  have hN : f ⁻¹' U' ∩ (fun x : c.Carrier => pastSliceActionPointGen Ψ
      (EuclideanSpace.single a s) (c.toSpaceTime (x, ⟨τ, hτ⟩))) ⁻¹'
        (c.toSpaceTime '' ((interior U ∩ Φ.source) ×ˢ univ)) ∈ 𝓝 b :=
    inter_mem (hfc.preimage_mem_nhds hU')
      (hAc.continuousAt.preimage_mem_nhds (hWo.mem_nhds hAb))
  -- pull back to the chart
  have hbt : Φ b ∈ Φ.target := Φ.toPartialEquiv.map_source hb
  have hinvb : Φ.symm (Φ b) = b := Φ.toPartialEquiv.left_inv hb
  have hsymm : ContinuousAt (fun w => Φ.symm w) (Φ b) :=
    Φ.toOpenPartialHomeomorph.continuousAt_symm hbt
  have hball := inter_mem (hsymm.preimage_mem_nhds (by rwa [hinvb])) (Φ.open_target.mem_nhds hbt)
  obtain ⟨ε', hε', hsub'⟩ := Metric.mem_nhds_iff.1 hball
  refine ⟨ε', hε', fun z hz => ?_⟩
  obtain ⟨⟨hzU', ⟨y, t⟩, ⟨⟨hyU, hyS⟩, -⟩, hyt⟩, hzt⟩ := hsub' hz
  have hxS : Φ.symm z ∈ Φ.source := Φ.toPartialEquiv.map_target hzt
  have hΦx : Φ (Φ.symm z) = z := Φ.toPartialEquiv.right_inv hzt
  have hyt' : c.toSpaceTime (y, t) = ⟨⟨τ, c.times_subset hτ⟩,
      Ψ ⟨τ, c.times_subset hτ⟩ (EuclideanSpace.single a s) (c.slice ⟨τ, hτ⟩ (Φ.symm z))⟩ := hyt
  obtain ⟨rfl, hyx⟩ := c.eq_slice_of_toSpaceTime_eq (t := ⟨τ, hτ⟩) hyt'
  have hy₀' : c.toSpaceTime (y₀, ⟨τ, hτ⟩) = ⟨⟨τ, c.times_subset hτ⟩,
      Ψ ⟨τ, c.times_subset hτ⟩ (EuclideanSpace.single a s) (c.slice ⟨τ, hτ⟩ b)⟩ := hy₀
  have hy₀b := (c.eq_slice_of_toSpaceTime_eq (t := ⟨τ, hτ⟩) hy₀').2
  have hfx := (c'.eq_slice_of_toSpaceTime_eq (t := ⟨τ, hτ'⟩) (hfA (Φ.symm z))).2
  have hfb := (c'.eq_slice_of_toSpaceTime_eq (t := ⟨τ, hτ'⟩) (hfA b)).2
  have ho1 : windowChartOrbit Ψ c hτ Φ a s z = Φ y := windowChartOrbit_eq Ψ c hτ Φ hyt
  have ho0 : windowChartOrbit Ψ c hτ Φ a s (Φ b) = Φ y₀ :=
    windowChartOrbit_eq Ψ c hτ Φ (by rw [hinvb]; exact hy₀)
  have key : edist (Φ y) (Φ y₀) = edist z (Φ b) := by
    calc edist (Φ y) (Φ y₀) = riemannianEDistOf (c.metric τ) y y₀ :=
          (hdist y hyS y₀ hy₀S).symm
      _ = edist (c.slice ⟨τ, hτ⟩ y) (c.slice ⟨τ, hτ⟩ y₀) :=
          (hUiso y (interior_subset hyU) y₀ (mem_of_mem_nhds hU)).symm
      _ = edist (c'.slice ⟨τ, hτ'⟩ (f (Φ.symm z))) (c'.slice ⟨τ, hτ'⟩ (f b)) := by
          rw [hyx, hy₀b, hfx, hfb]
          rfl
      _ = riemannianEDistOf (c'.metric τ) (f (Φ.symm z)) (f b) :=
          hU'iso _ hzU' _ (mem_of_mem_nhds hU')
      _ = riemannianEDistOf (c.metric τ) (Φ.symm z) b := hfiso τ hτo hτneg _ b
      _ = edist (Φ (Φ.symm z)) (Φ b) := hdist _ hxS b hb
      _ = edist z (Φ b) := by rw [hΦx]
  rw [ho1, ho0, ← dist_eq_norm, ← dist_eq_norm, dist_edist, dist_edist, key]

/-- **(P-a-1) `WindowChartLevelFlatSegmentStatement` over (O-1a) alone**, with (O-1b) proved
(`windowChartOrbitIsometry`). -/
theorem windowChartLevelFlatSegment_of_orbitLocal (hloc : WindowChartOrbitLocalStatement.{u}) :
    WindowChartLevelFlatSegmentStatement.{u} :=
  windowChartLevelFlatSegment_of_orbitChildren hloc windowChartOrbitIsometry

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The general-`n` past curvature decay over (O-1a) alone.** -/
theorem centredPastCurvatureDecayGen_of_orbitLocal {n : ℕ}
    (hloc : WindowChartOrbitLocalStatement.{u}) : CentredPastCurvatureDecayStatementGen.{u} E n :=
  centredPastCurvatureDecayGen_of_chartSegment (windowChartLevelFlatSegment_of_orbitLocal hloc)

/-- **Headline A (general `n`) over (O-1a) alone.** -/
theorem centredPastFlatChartsGen_of_orbitLocal {n : ℕ}
    (hloc : WindowChartOrbitLocalStatement.{u}) : CentredPastFlatChartsStatementGen.{u} E n :=
  centredPastFlatChartsGen_of_chartSegment (windowChartLevelFlatSegment_of_orbitLocal hloc)

/-- **κ4-Gen over (O-1a) alone.** -/
theorem centredLimitWindowLevelSurvivalGen_of_orbitLocal {n : ℕ}
    (hloc : WindowChartOrbitLocalStatement.{u}) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  centredLimitWindowLevelSurvivalGen_of_chartSegment
    (windowChartLevelFlatSegment_of_orbitLocal hloc)

end RicciFlow.Bamler.Structure
