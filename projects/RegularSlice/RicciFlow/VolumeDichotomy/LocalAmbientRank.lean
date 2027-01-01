/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.DenseFourierLocalFactor
import RicciFlow.VolumeDichotomy.FactorChartRankPropagation

/-! # Frame-independent rank propagation in a Gaussian product patch -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The rank invariant used in overlapping charts of the ambient four-flow. -/
def ambientRankUpToTwo (g : SmoothRiemannianMetric I M) (x : M) : ℕ :=
  rankUpToTwo (metricScalarAt g x) (curvDerivNorm 0 g x)

/-- A true Ricci-flow product patch gives spatial local constancy at the
reference time and temporal monotonicity along the entire reference worldline
inside that patch. These conclusions depend only on ambient scalar invariants. -/
theorem CoordinateLocalRicciFactorAt.rank_comparisons
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {a b t₀ : ℝ} {ht₀ : t₀ ∈ Ioo a b} {x : M} {f : ℝ → M → ℝ}
    (h : CoordinateLocalRicciFactorAt S a b t₀ ht₀ x f)
    (hc : ∀ r ∈ Ioo a b, ∀ y, metricAlgebraicCurvatureTensorAt (S.family.metric r) y ∈
      algebraicCurvatureOperatorNonnegativeCone) :
    (∀ᶠ y in 𝓝 x, ambientRankUpToTwo (S.family.metric t₀) y =
      ambientRankUpToTwo (S.family.metric t₀) x) ∧
    MonotoneOn (fun r => ambientRankUpToTwo (S.family.metric r) x) (Ioo a b) := by
  obtain ⟨V,hd,K,O,p,z,φ,hφ,F,hF,hx,hprod,_,_⟩ := h
  let P := perpSpace (S.family.metric t₀) x (V x)
  let J := perpModel (S.family.metric t₀) x (V x)
  let : J.Boundaryless := ⟨by ext u; exact ⟨fun _ => trivial,fun _ => ⟨u,rfl⟩⟩⟩
  let : ProperSpace P := FiniteDimensional.proper_rclike (K := ℝ) (E := P)
  let : SigmaCompactSpace K := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J K.isOpen)
  have hr (r : ℝ) (h : r ∈ Ioo a b) (v : K × O) :
      ambientRankUpToTwo (S.family.metric r) (φ v) =
        min (nativeMetricCurvatureRank (F.family.metric r) v.1) 2 :=
    rankUpToTwo_eq_product_factor (E := P) (I := J) _ _ _ φ hφ (hprod r h) v hd (by simp)
      (hc r h (φ v))
  have hcone (r : ℝ) (h : r ∈ Ioo a b) (y : K) :
      metricAlgebraicCurvatureTensorAt (F.family.metric r) y ∈
        algebraicCurvatureOperatorNonnegativeCone :=
    factor_cone_of_product_chart (E := P) (I := J) _ _ _ φ hφ (hprod r h) (y,z) (hc r h _)
  have hcomp {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t) :=
    factorSolution_rank_comparison_on_component (I := J) F hF hd p hst
      (fun r (h : r ∈ Icc s t) => show r ∈ Ioo a b from ⟨hs.1.trans_le h.1,h.2.trans_lt ht.2⟩)
      (fun r (h : r ∈ Icc s t) => hcone r ⟨hs.1.trans_le h.1,h.2.trans_lt ht.2⟩)
  constructor
  · let s := (a+t₀)/2
    have hs : s ∈ Ioo a b := by dsimp [s]; constructor <;> linarith [ht₀.1,ht₀.2]
    have hs' : s < t₀ := by dsimp [s]; linarith [ht₀.1]
    have hU : ∀ᶠ v : K × O in 𝓝 (p,z), v.1 ∈ connectedComponent p :=
      continuous_fst.continuousAt ((connectedComponentOpen (I := J) p).isOpen.mem_nhds
        mem_connectedComponent)
    rw [← hx,← hφ.isLocalHomeomorph.map_nhds_eq,Filter.eventually_map]
    filter_upwards [hU] with v hv
    rw [hr t₀ ht₀ v,hr t₀ ht₀ (p,z)]
    exact congrArg (fun n => min n 2) ((hcomp hs ht₀ hs' v.1 hv).2.symm)
  · intro s hs t ht hst
    rcases hst.eq_or_lt with he|he
    · exact he ▸ le_rfl
    change ambientRankUpToTwo (S.family.metric s) x ≤ ambientRankUpToTwo (S.family.metric t) x
    rw [← hx,hr s hs (p,z),hr t ht (p,z)]
    exact min_le_min_right 2 (hcomp hs ht he p mem_connectedComponent).1

end RicciFlow.VolumeDichotomy
