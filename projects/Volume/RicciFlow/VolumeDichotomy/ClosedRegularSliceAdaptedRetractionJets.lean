/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceCoordinateRetraction
import DifferentialGeometry.Topology.Manifold.ChartPartialDiffeomorph
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
import Mathlib.Geometry.Manifold.Instances.Real

/-! # All backward derivatives in coordinates adapted to the prescribed limiting chart -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The same retraction that recovers the actual position converges with every derivative
in coordinates adapted to the limiting chart. One domain and row offset precede all jets. -/
theorem closedRegularSlice_adapted_jets_of_coordinate_observations
    {d n m : ℕ} {M V : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
    (u : ℕ → M → EuclideanSpace ℝ (Fin m)) (f : Fin m → M → ℝ)
    (su : ∀ i, ContMDiff (𝓡 d) (𝓡 m) ∞ (u i)) (sf : ∀ j, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (f j))
    {T : Set (EuclideanSpace ℝ (Fin m))} (tube : IsOpen T)
    (q : EuclideanSpace ℝ (Fin m) → V) (sq : ContMDiffOn (𝓡 m) (𝓡 n) ∞ q T)
    (b : M → V) (p : M) (db : IsLocalDiffeomorphAt (𝓡 d) (𝓡 n) ∞ b p)
    (near : ∀ᶠ y in 𝓝 p, let v := WithLp.toLp 2 (fun j => f j y); v ∈ T ∧ q v = b y)
    (jets : ∀ j, MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) p).target
      (fun i => scalarOnE (I := 𝓡 d) p (fun y => u i y j)) (scalarOnE (I := 𝓡 d) p (f j))) :
    let c := extChartAtPartialDiffeomorph (𝓡 d) ∞ p
    ∃ (D : PartialDiffeomorph (𝓡 n) (𝓡 d) V (EuclideanSpace ℝ (Fin d)) ∞)
      (W : Set (EuclideanSpace ℝ (Fin d))) (o : ℕ), IsOpen W ∧ c p ∈ W ∧ W ⊆ c.target ∧
      (∀ z ∈ W, b (c.symm z) ∈ D.source ∧ D (b (c.symm z)) = z) ∧
      (∀ i z, z ∈ W → q (u (i+o) (c.symm z)) ∈ D.source) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun z => D (q (u (i+o) (c.symm z)))) W) ∧
      MapCInfConvergenceOnCompacts W (fun i z => D (q (u (i+o) (c.symm z)))) id := by
  intro c
  let a (i : ℕ) (z : EuclideanSpace ℝ (Fin d)) (j : Fin m) := u i (c.symm z) j
  let B := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
  let e (z : EuclideanSpace ℝ (Fin d)) (j : Fin m) := f j (c.symm z)
  let T' := B ⁻¹' T
  let z := c p
  have src : p ∈ c.source := mem_extChartAt_source p
  have inz : z ∈ c.target := c.map_source src
  have back : c.symm z = p := c.left_inv src
  have row (j : Fin m) (i : ℕ) := scalarOnE_contDiffOn p
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff).comp (su i))
  have lim j := scalarOnE_contDiffOn p (sf j)
  have joint : MapCInfConvergenceOnCompacts c.target a e :=
    mapCInfConvergence_pi c.open_target jets row lim
  have smoothRow (i : ℕ) : ContDiffOn ℝ ∞ (a i) c.target :=
    contDiffOn_pi.mpr fun j => row j i
  have smoothLimit : ContDiffOn ℝ ∞ e c.target := contDiffOn_pi.mpr lim
  have sq' : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) (𝓡 n) ∞ (q ∘ B) T' :=
    sq.comp B.contDiff.contMDiff.contMDiffOn (fun _ h => h)
  have dc := c.symm.isLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ inz
  have loc := (c.contMDiffOn_invFun.continuousOn.continuousAt (c.open_target.mem_nhds inz))
  change Tendsto c.symm (𝓝 z) (𝓝 (c.symm z)) at loc
  rw [back] at loc
  have eq : ∀ᶠ y in 𝓝 z, e y ∈ T' ∧ q (B (e y)) = b (c.symm y) := loc.eventually near
  have db' : IsLocalDiffeomorphAt (𝓡 d) (𝓡 n) ∞ b (c.symm z) := by rwa [back]
  let inv := dc.comp (K := 𝓡 n) (P := V) db'
  let D := inv.localInverse
  let tube' := T' ∩ (q ∘ B) ⁻¹' D.source
  have ot : IsOpen tube' := sq'.continuousOn.isOpen_inter_preimage
    (tube.preimage B.continuous) D.open_source
  obtain ⟨O,good,oO,pO⟩ := mem_nhds_iff.mp eq
  let patch := (c.target ∩ e ⁻¹' tube') ∩ (D.target ∩ O)
  have openPatch : IsOpen patch :=
    (smoothLimit.continuousOn.isOpen_inter_preimage c.open_target ot).inter (D.open_target.inter oO)
  have atD : q (B (e z)) ∈ D.source := by
    rw [eq.self_of_nhds.2]
    exact inv.localInverse_mem_source
  have pPatch : z ∈ patch :=
    ⟨⟨inz,eq.self_of_nhds.1,atD⟩,inv.localInverse_mem_target,pO⟩
  have source : patch ⊆ c.target := fun _ h => h.1.1
  have into : MapsTo e patch tube' := fun _ h => h.1.2
  have fix : ∀ y ∈ patch, (D ∘ (q ∘ B)) (e y) = y := by
    intro y hy
    change D (q (B (e y))) = y
    rw [(good hy.2.2).2]
    exact inv.localInverse_left_inv hy.2.1
  have compSmooth : ContDiffOn ℝ ∞ (D ∘ (q ∘ B)) tube' :=
    (inv.contMDiffOn_localInverse.comp (sq'.mono inter_subset_left) (fun _ h => h.2)).contDiffOn
  obtain ⟨W,op,inside,sub,o,lands,allJets,_,_⟩ :=
    closedRegularSlice_retracted_inverse_jets_and_local_injectivity openPatch ot a e
      (D ∘ (q ∘ B)) (fun K hK h => joint K hK (h.trans source))
      (fun i => (smoothRow i).mono source) (smoothLimit.mono source) compSmooth into fix
      {z} isCompact_singleton (singleton_subset_iff.mpr pPatch)
  refine ⟨D,W,o,op,singleton_subset_iff.mp inside,sub.trans source,?_,?_,?_,allJets⟩
  · intro y hy
    have h := sub hy
    exact ⟨(good h.2.2).2 ▸ h.1.2.2,inv.localInverse_left_inv h.2.1⟩
  · exact fun i y hy => (lands i hy).2
  · exact fun i => compSmooth.comp ((smoothRow (i+o)).mono (sub.trans source)) (lands i)

end RicciFlow.VolumeDichotomy
