/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedModelScalarConvergence
import RicciFlow.Pseudolocality.Compactness.PointedModelGeometry
import RicciFlow.Analysis.Entropy.SlicePerelmanGeometricConvergence
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import RicciFlow.Pseudolocality.Kernel.PotentialConvergence
import RicciFlow.Geometry.Manifold.SpacetimeChartInverse
import RicciFlow.Pseudolocality.Compactness.PointedKernelBounds
import RicciFlow.Geometry.Manifold.CountableBufferedCover
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits
import RicciFlow.Geometry.Operator.IntrinsicFromParabolicChart
import DifferentialGeometry.Geometry.Operator.Restriction
import RicciFlow.Pseudolocality.Compactness.PointedEuclideanBounds
import RicciFlow.Pseudolocality.Compactness.PointedKernelEquation
import RicciFlow.Pseudolocality.Compactness.PointedKernelMass
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Parabolic.LocalCylinder.UniformSliceMass

/-! # Smooth convergence of the actual original pointed Harnack densities -/
set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff ENNReal Topology BigOperators NNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    MeasurableSpace (L.domain k) := borel (L.domain k)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    BorelSpace (L.domain k) := ⟨rfl⟩

private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Calculus.Compactness
open RicciFlow.Analysis.Entropy
open DifferentialGeometry.Tensor.Coordinates

namespace ClosedPointedFlowLimit

/-- The same original density and geometric convergence give smooth convergence
of the actual original Harnack densities. All differential inputs are derived,
and exact pullback and restriction identities retain the original fields. -/
theorem original_harnack_density_convergence_in_domain_chart
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (v : ℝ × L.space.M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ))
    (hpos : ∀ i t, t ∈ Ioo 0 T → ∀ x, 0 < u i t x)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (hvpos : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z)
    (hconv : ∀ c : OpenPartialHomeomorph (ℝ × L.space.M) (ℝ × Ec (E := E)),
      ContMDiffOn 𝓘(ℝ, ℝ × Ec (E := E)) (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
        (fun n z => u (L.subseq (φ n)) (c.symm z).1 (L.maps.map (φ n) (c.symm z).2))
        (fun z => v (c.symm z)))
    (k : ℕ) (p : L.domain k) {σ : ℝ} (hσ : 0 < σ) (hσT : σ < T) :
    MapCInfConvergenceOnCompacts (Ioo 0 σ ×ˢ (extChartAt I p).target)
      (fun n (z : ℝ × E) => slicePerelmanV (g (L.subseq (φ n)) (-z.1))
        (u (L.subseq (φ n)) z.1) z.1
        (L.maps.map (φ n) ((extChartAt I p).symm z.2).val))
      (fun z => slicePerelmanV (L.flow (-z.1)) (fun x => v (z.1, x)) z.1
        ((extChartAt I p).symm z.2).val) := by
  let N := L.tail k
  let ψ := fun n => φ (n + N)
  have hψ : StrictMono ψ := fun a b hab => hφ (Nat.add_lt_add_right hab N)
  have htail (n : ℕ) : L.tail k ≤ ψ n :=
    (by omega : N ≤ n + N).trans (hφ.id_le (n + N))
  have hcψ := fun c hc => (hconv c hc).comp_tendsto_atTop (tendsto_add_atTop_nat N)
  have hsc := L.original_density_potential_model_chart_convergence u ψ hψ v hu hpos
    hv hvpos hcψ k p
  have hgeom := L.backward_model_geometry_convergence hg k p ψ hψ hσ hσT
  let U := Ioo 0 σ ×ˢ (extChartAt I p).target
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) p)
  let gn := fun n t => L.localMetric k (ψ n) (-t)
  let g₀ := fun t => (L.flow (-t)).restrictOpen (L.domain k)
  let un := fun n t (x : L.domain k) => u (L.subseq (ψ n)) t (L.maps.map (ψ n) x.val)
  let u₀ := fun t (x : L.domain k) => v (t, x.val)
  have hsub : Ioo 0 σ ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hσT.le
  have hun (n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (un n)) (Ioo 0 σ ×ˢ univ) :=
    (L.local_pullback_density_contMDiffOn u hu k (ψ n) (htail n)).mono
      (prod_mono hsub Subset.rfl)
  have hinc : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × L.domain k => (z.1, z.2.val)) :=
    contMDiff_fst.prodMk ((contMDiff_subtype_val (I := I)).comp contMDiff_snd)
  have hu₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u₀) (Ioo 0 σ ×ˢ univ) :=
    hv.comp hinc.contMDiffOn (fun z hz => ⟨hsub hz.1, mem_univ _⟩)
  have hpn (n : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 σ) (x : L.domain k) : 0 < un n t x :=
    hpos (L.subseq (ψ n)) t (hsub ht) _
  have hp₀ (t : ℝ) (ht : t ∈ Ioo 0 σ) (x : L.domain k) : 0 < u₀ t x :=
    hvpos _ ⟨hsub ht, mem_univ _⟩
  let D := RealTimeInterval.closed (-T) 0 (by linarith)
  let Sn := fun n => ({ base.metric := L.localMetric k (ψ n) } :
    SolutionOn (I := I) (M := L.domain k) D)
  let S₀ := ({ base.metric := fun t => (L.flow t).restrictOpen (L.domain k) } :
    SolutionOn (I := I) (M := L.domain k) D)
  have hreg (t : ℝ) (ht : t ∈ Ioo 0 σ) : 0 - t ∈ D.regular := by
    change 0 - t ∈ Ioo (-T) 0
    constructor <;> linarith [ht.1, ht.2]
  have hgn (n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × L.domain k => (⟨z.2, (gn n z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ioo 0 σ ×ˢ univ) := by
    simpa only [zero_sub] using RicciFlow.Geometry.Flow.contMDiffOn_reverse_solution_metric
      (Sn n) (L.localMetric_isSolutionOn hg k (ψ n)) 0 hreg
  have hg₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × L.domain k => (⟨z.2, (g₀ z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ioo 0 σ ×ˢ univ) := by
    simpa only [zero_sub] using RicciFlow.Geometry.Flow.contMDiffOn_reverse_solution_metric
      S₀ (L.restricted_isSolutionOn k) 0 hreg
  have huc : MapCInfConvergenceOnCompacts U
      (fun n z => scalarOnE (I := I) p (un n z.1) z.2)
      (fun z => scalarOnE (I := I) p (u₀ z.1) z.2) := by
    intro K hK hKU
    exact hsc.1 K hK (fun z hz => ⟨hsub (hKU hz).1, (hKU hz).2⟩)
  have hc := mapCInfConvergence_slicePerelmanV_of_coordinate_geometry gn g₀ un u₀ p
    isOpen_Ioo (fun _ ht => ht.1) hgn hg₀ hun hu₀ hpn hp₀
    hgeom.2.2.1 hgeom.2.2.2.1 hgeom.2.2.2.2 huc
  have heq (n : ℕ) (z : ℝ × E) (hz : z ∈ U) :
      slicePerelmanV (gn n z.1) (un n z.1) z.1 ((extChartAt I p).symm z.2) =
        slicePerelmanV (g (L.subseq (ψ n)) (-z.1)) (u (L.subseq (ψ n)) z.1) z.1
          (L.maps.map (ψ n) ((extChartAt I p).symm z.2).val) := by
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u (L.subseq (ψ n)) z.1) :=
      (hu (L.subseq (ψ n))).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨hsub hz.1, mem_univ x⟩)
    have hh := slicePerelmanV_localPull (g (L.subseq (ψ n)) (-z.1))
      (L.localMap k (ψ n) (htail n)) (L.localDiffeomorph k (ψ n) (htail n))
      (u (L.subseq (ψ n)) z.1) hs (hpos (L.subseq (ψ n)) z.1 (hsub hz.1))
      hz.1.1 ((extChartAt I p).symm z.2)
    simpa only [gn, un, L.localMetric_eq_pullback k (ψ n) (htail n), Function.comp_def,
      L.localMap_eq k (ψ n) (htail n)] using hh
  have heq₀ (z : ℝ × E) (hz : z ∈ U) :
      slicePerelmanV (g₀ z.1) (u₀ z.1) z.1 ((extChartAt I p).symm z.2) =
        slicePerelmanV (L.flow (-z.1)) (fun x => v (z.1, x)) z.1
          ((extChartAt I p).symm z.2).val := by
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => v (z.1, x)) :=
      hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun x => ⟨hsub hz.1, mem_univ x⟩)
    exact slicePerelmanV_restrictOpen (L.flow (-z.1)) (L.domain k) (fun x => v (z.1, x))
      hs (fun x => hvpos _ ⟨hsub hz.1, mem_univ x⟩) hz.1.1 ((extChartAt I p).symm z.2)
  have hfinal := hc.congr hU (fun n z hz => (heq n z hz).symm) (fun z hz => (heq₀ z hz).symm)
  exact (mapCInfConvergenceOnCompacts_shift_iff U
    (fun n (z : ℝ × E) => slicePerelmanV (g (L.subseq (φ n)) (-z.1))
      (u (L.subseq (φ n)) z.1) z.1
      (L.maps.map (φ n) ((extChartAt I p).symm z.2).val))
    (fun z => slicePerelmanV (L.flow (-z.1)) (fun x => v (z.1, x)) z.1
      ((extChartAt I p).symm z.2).val) N).mp hfinal

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
