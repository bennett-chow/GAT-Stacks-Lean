/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCoveredHighRadiusCompactClosure
import RicciFlow.VolumeDichotomy.ClosedOriginalDistinguishedSpacetimeShellMass
import RicciFlow.VolumeDichotomy.ClosedOriginalCharacteristicCutoffGeometry
import RicciFlow.VolumeDichotomy.ClosedOriginalCoveredClockFiberRadiusPositive
import RicciFlow.VolumeDichotomy.ClosedCharacteristicSurvivalFromRadiusShells
import RicciFlow.VolumeDichotomy.ClosedCharacteristicPhysicalRadiusShell

/-! # Almost-everywhere survival in the original covered spacetime -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow MeasureTheory MeasureTheory.ProbabilityMeasure
open Topology RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


/-- On the actual prescribed clock fibers, smooth cutoffs at the original radius and
transport on the open survivor domains suffice for conull backward survival. The
positive initial radius, integrated shell mass, speed bound, and compactness of
each positive-radius potential sublevel come from the closed presentation. -/
theorem original_backward_survival_of_joint_cutoffs_and_partial_transport
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
      (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) (σ ∘ κ) =
          P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ)
      {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ,
        ∃ j, ∃ y : (K j).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
    :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let S := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let data := P.original_strict_past_setting full cc
    let hC := data.hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
    let F := coveredDistinguishedPotential S (data.ordConnected_times none) A n W
    ∃ (ρ : S.flow.SpaceTime → ℝ≥0∞) (G : SmoothRiemannianMetric J X),
      let Z := CoveredSpacetime.characteristic G F
      let R (x : X) := ρ (CoveredRegularSpacetime.nativePoint x).val
      (∀ j (y : (K j).lim.Carrier) t, ρ ((K j).lim.toSpaceTime (y,t)) =
        P.originalAncientChartRadius σ (K j) t y) ∧ CoveredSpacetime.HasTimeProductMetric G ∧
      ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)) ∧
      (∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1) ∧
      ∀ {a b : ℝ}, a ≤ b → b < 0 → ∀ (ν : ℝ → Measure X) [SFinite (ν b)],
        (∀ t ∈ Icc a b, ∃ ht : t ∈ S.times,
          let V := P.originalAtlasSliceDomain σ K t n
          let μ : Measure _ := S.conjugate.probability ⟨t,ht⟩
          let native (x : V) := SliceManifold.toSlice (F := S.flow) ht x.val
          ∃ e : V → X, IsClosedEmbedding e ∧
            (∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : S.flow.regularPart)) ∧
            (μ.comap native).map e = ν t) →
        (∀ t ∈ Icc a b, ((ν b).restrict
          {x | t-b ∈ maximalIntegralCurveInterval Z x}).map
          (fun x => maximalIntegralCurve Z x (t-b)) ≤ ν t) →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ∃ χ : X → ℝ,
          ContMDiff J 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
          (∀ x, R x ≤ ENNReal.ofReal r → χ x = 0) ∧
          (∀ x, ENNReal.ofReal (2*r) ≤ R x → χ x = 1) ∧
          ∀ x, |mvfderiv J χ x (Z x)| ≤ (D/r^2) * Real.sqrt (G.inner x (Z x) (Z x))) →
        ∀ᵐ x ∂ν b, a-b ∈ maximalIntegralCurveInterval Z x := by
  intro cc S n A X J data hC F
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  let : BorelSpace X := borelSpace_borelOf _
  obtain ⟨ρ,G,idρ,product,sZ,clock,conserved,speed⟩ :=
    P.exists_original_characteristic_cutoff_geometry hdim full pole conc h17 hthree hε good
      W anchor σ mono K
  let Z := CoveredSpacetime.characteristic G F
  let R (x : X) := ρ (CoveredRegularSpacetime.nativePoint x).val
  refine ⟨ρ,G,idρ,product,sZ,clock,?_⟩
  intro a b ab past ν _ laws transport cut
  obtain ⟨D,hD,cut⟩ := cut
  let r (j : ℕ) : ℝ := (1/2) * (1 / ((j : ℝ)+1))
  have shrink : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2 : ℝ)
  have rad (j : ℕ) : r j ∈ Ioo (0 : ℝ) 1 := by
    have le : 1 / ((j : ℝ)+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨by dsimp [r]; positivity,by dsimp [r]; linarith⟩
  have slab (v : ℝ) (hv : v ∈ Icc (a-b) 0) : b+v ∈ Icc a b := by
    constructor <;> linarith [hv.1,hv.2]
  have supported (t : ℝ) (ht : t ∈ Icc a b) :
      ∀ᵐ x ∂ν t, CoveredSpacetime.clock x = t ∧ 0 < R x := by
    obtain ⟨admit,e,closed,pt,eqn⟩ := laws t ht
    rw [← eqn]
    exact P.original_covered_clock_fiber_positive_radius_ae hdim full pole conc h17 hthree
      σ mono K ⟨t,admit⟩ n e closed pt ρ idρ
  have sF := covered_distinguished_potential_joint_smooth S
    (data.ordConnected_times none) A n hC inter_subset_left W
  apply ae_iff.mpr
  apply maximal_backward_survival_ae_of_positive_radius_shells G CoveredSpacetime.clock F
    (CoveredRegularSpacetime.contMDiff_clock hC) sF Z sZ conserved speed
    (show a-1 < a by linarith) ab (show b < b/2 by linarith) past (ν b) (fun v => ν (b+v))
    R (supported b ⟨ab,le_rfl⟩) (fun v hv => (supported _ (slab v hv)).mono fun _ hx => hx.1)
    (fun v hv => by
      have moved := transport (b+v) (slab v hv)
      rw [show (b+v)-b = v by ring] at moved
      exact moved) r (fun j => (rad j).1) shrink
    (fun k j => P.original_covered_high_radius_potential_sublevel_compact_closure hdim
      full pole conc h17 hthree hε good W anchor polePoint σ mono stable K cover ρ idρ
      (a-1) (b/2) ((k : ℝ)+1) (r j) (by linarith) (rad j).1)
    D hD (fun j => cut _ (rad j))
  intro k
  obtain ⟨B,_,c,hc,pack⟩ := P.original_covered_distinguished_spacetime_shell_mass hdim
    full pole conc h17 hthree hε good W anchor σ mono K stable polePoint (-a) ((k : ℝ)+1)
      (neg_pos.mpr past)
  apply eventual_elapsed_mass_of_physical_radius_packing CoveredSpacetime.clock F R ν a b
    ((k : ℝ)+1) B c hc _ r (fun j => (rad j).1) shrink
  intro u hu small U op test
  exact pack u hu small (Icc a b) measurableSet_Icc (by simp) ρ idρ U op test ν laws

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
