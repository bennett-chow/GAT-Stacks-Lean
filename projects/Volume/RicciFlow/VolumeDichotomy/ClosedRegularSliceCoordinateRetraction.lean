/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceRetractedChartInjectivity
import DifferentialGeometry.Topology.Manifold.ChartPartialDiffeomorph
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Inverting a physical map from its scalar observations in a prescribed chart -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Componentwise smooth convergence in a regular chart gives one neighborhood on
which all sufficiently late retracted maps are injective local diffeomorphisms. -/
theorem closedRegularSlice_local_inverse_from_coordinate_jets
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
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∀ᶠ i in atTop,
      MapsTo (u i) W T ∧ IsLocalDiffeomorphOn (𝓡 d) (𝓡 n) ∞ (q ∘ u i) W ∧ InjOn (q ∘ u i) W := by
  let c := extChartAtPartialDiffeomorph (𝓡 d) ∞ p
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
  have invert : IsLocalDiffeomorphAt (𝓡 d) (𝓡 n) ∞ ((q ∘ B) ∘ e) z :=
    DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (eq.mono fun _ h => h.2)
      (dc.comp (K := 𝓡 n) (P := V) db')
  obtain ⟨U,op,hz,sub,late⟩ := closedRegularSlice_eventually_injective_retracted_charts
    c.open_target (tube.preimage B.continuous) a e (q ∘ B) joint smoothRow smoothLimit sq' z inz
    eq.self_of_nhds.1 invert
  let W := c.source ∩ c ⁻¹' U
  have ow : IsOpen W := c.toOpenPartialHomeomorph.isOpen_inter_preimage op
  refine ⟨W,ow,⟨src,hz⟩,?_⟩
  filter_upwards [late] with i hi
  have agree {x : M} (hx : x ∈ W) : B (a i (c x)) = u i x :=
    congrArg (u i) (c.left_inv hx.1)
  refine ⟨fun x hx => agree hx ▸ hi.1 hx.2,?_,?_⟩
  · intro x
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq
      (g := ((q ∘ B) ∘ a i) ∘ c)
    · filter_upwards [ow.mem_nhds x.2] with y hy using congrArg q (agree hy).symm
    · exact (c.isLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ x.2.1).comp (K := 𝓡 n) (P := V)
        (hi.2.1 ⟨c x.val,x.2.2⟩)
  · intro y hy w hw same
    apply c.injOn hy.1 hw.1
    apply hi.2.2 hy.2 hw.2
    exact (congrArg q (agree hy)).trans (same.trans (congrArg q (agree hw)).symm)

end RicciFlow.VolumeDichotomy
