/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import DiskMeasure

/-! # The smoothing envelope for the prescribed crossing equations -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential

open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "vol" => riemannianVolumeMeasure II G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold

local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

open Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

open private inverse_axes from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFactorChart

private theorem chart_measure {m : ℕ} (h : SmoothRiemannianMetric II G)
    (hd : Module.finrank ℂ E = m) (χ : OpenPartialHomeomorph G (Model m))
    (hc : ContMDiffOn IC 𝓘(ℂ, Model m) ∞ χ χ.source)
    (hi : ContMDiffOn 𝓘(ℂ, Model m) IC ∞ χ.symm χ.target)
    (T : (Fin m → ℂ) ≃L[ℂ] Model m)
    (ht : MapsTo T (closedBall 0 1) χ.target) (p : G) (hp : p ∈ χ.source) (hz : χ p = 0) :
    let ν := vol h
    ∃ (W : Set G) (φ : (Fin m → ℂ) → G) (N : ℕ),
      IsOpen W ∧ p ∈ W ∧ Measurable φ ∧
      ((ν univ)⁻¹ • ν).restrict W ≤ N • (polydiskArea (Fin m)).map φ ∧
      ContinuousOn φ (closedBall 0 1) ∧ EqOn φ (χ.symm ∘ T) (closedBall 0 1) := by
  intro ν
  let b := Module.finBasisOfFinrankEq ℂ E hd
  let e : (Fin m → ℂ) ≃L[ℂ] E := b.equivFun.symm.toContinuousLinearEquiv
  let L := e.symm.trans T
  let c := L.toHomeomorph.toOpenPartialHomeomorph.trans χ.symm
  have realχ : ContMDiffOn II 𝓘(ℝ, Model m) ∞ χ χ.source := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    have h := hc.contMDiffAt (χ.open_source.mem_nhds hy)
    rw [contMDiffAt_iff] at h ⊢
    exact ⟨h.1, by simpa only [mfld_simps] using h.2.restrict_scalars ℝ⟩
  have realInv : ContMDiffOn 𝓘(ℝ, Model m) II ∞ χ.symm χ.target :=
    fun y hy => (inverse_axes χ hc hi y hy).1.contMDiffWithinAt
  let Ψ : PartialDiffeomorph II II E G 1 :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := ((realInv.comp (L.contDiff.restrict_scalars ℝ).contMDiff.contMDiffOn
        (fun _ hy => hy.2))).of_le (by simp)
      contMDiffOn_invFun := ((L.symm.contDiff.restrict_scalars ℝ).contMDiff.comp_contMDiffOn
        (realχ.mono (fun _ hy => hy.1))).of_le (by simp) }
  have et (x) : L (e x) = T x := by simp [L]
  have sub : MapsTo e (closedBall 0 1) Ψ.source := by
    intro z hz'
    exact ⟨mem_univ _, show L (e z) ∈ χ.target by rw [et]; exact ht hz'⟩
  let : Nonempty G := ⟨p⟩
  have : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  obtain ⟨φ, N, hφ, eq, est⟩ := disk_measure h Ψ e sub (ν univ)⁻¹
    (ENNReal.inv_ne_top.mpr (isOpen_univ.measure_ne_zero _ univ_nonempty))
  have agree : EqOn φ (χ.symm ∘ T) (closedBall 0 1) := by
    intro z h
    exact (eq h).trans (congrArg χ.symm (et z))
  refine ⟨Ψ '' (e '' ball 0 1), φ, N, ?_, ?_, hφ, est,
    (χ.continuousOn_symm.comp T.continuous.continuousOn ht).congr agree, agree⟩
  · exact c.isOpen_image_of_subset_source (e.toHomeomorph.isOpenMap _ isOpen_ball)
      (sub.mono_left ball_subset_closedBall).image_subset
  · refine ⟨e 0, ⟨0, mem_ball_self one_pos, rfl⟩, ?_⟩
    change χ.symm (L (e 0)) = p
    rw [et, map_zero, ← hz, χ.left_inv hp]

end MMPCheck.Projective
end
