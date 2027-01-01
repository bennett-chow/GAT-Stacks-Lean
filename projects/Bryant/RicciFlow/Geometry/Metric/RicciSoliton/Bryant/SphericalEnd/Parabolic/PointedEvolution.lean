/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.CanonicalWindow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.RoundSlabLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.WindowImages
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedCylinderWindows
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier
import DifferentialGeometry.Geometry.Metric.Pullback.LocalRestriction

/-! # Pointed smooth spatial convergence uniformly through every pre-extinction slab

The time-independent marked charts from time zero also parametrize the true
evolving canonical metrics. On every exhausting window their pulled-back tensors
converge in all spatial derivatives uniformly on the closed time slab.
-/

noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private local instance : NeZero (Module.finrank ℝ (Euc 3 × ℝ)) := ⟨by simp [Euc]⟩
private local instance : ConnectedSpace RoundLink := Subtype.connectedSpace
  (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))
private abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
private abbrev win (k : ℕ) := cylinderWindow ((k : ℝ) + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {p : ℕ → M} {r : ℕ → ℝ} {α : RoundLink} (D : PointedCylinderWindowLimit g p r α)
  (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
  (hc : DifferentialGeometry.RiemannianMetricComplete g)
  (hE : IntrinsicSphericalEndEstimates C)

include hE in
/-- Exactly the same pointed diffeomorphisms as at time zero realize compact
smooth spatial convergence of the evolving rescaled soliton, uniformly for every
closed time slab strictly before extinction. -/
theorem PointedCylinderWindowLimit.canonical_convergence
    (hp : Tendsto (fun n => f (p n)) atTop atTop)
    (hrR : Tendsto (fun n => r n * metricScalarAt g (p n)) atTop (𝓝 (3 / 2 : ℝ))) :
    ∀ k : ℕ, ∃ N : ℕ, ∃ hU : ∀ i, (win k : Set RoundCylinder) ⊆ (D.chart (i+N)).source,
      ∀ b ∈ Ioo (0 : ℝ) 1, ∀ K : Set (win k), IsCompact K → ∀ j : ℕ, ∀ ε > (0 : ℝ),
        ∀ᶠ i in atTop, ∀ t ∈ Icc (0 : ℝ) b,
          metricDerivNormSupOn K j (cylinderChartMetric
            (pointedCanonicalMetric hc hs.soliton (r (i+N)) (D.scale_pos _) t)
            (D.chart (i+N)) (win k) (hU i))
            ((ancientCylinderMetric (t-1)).restrictOpen (win k))
            ((ancientCylinderMetric (-1)).restrictOpen (win k)) < ε := by
  classical
  let G i t := pointedCanonicalMetric hc hs.soliton (r i) (D.scale_pos i) (t+1)
  let g₀ i := scaleMetric (r i)⁻¹ (inv_pos.mpr (D.scale_pos i)) g
  have hiwin (k : ℕ) : ∃ N : ℕ, ∃ hU : ∀ i, (win k : Set RoundCylinder) ⊆ (D.chart (i+N)).source,
      MetricCInfConvergenceOnCompacts
        (fun i => cylinderChartMetric (g₀ (i+N)) (D.chart (i+N)) (win k) (hU i))
        ((ancientCylinderMetric (-1)).restrictOpen (win k))
        ((ancientCylinderMetric (-1)).restrictOpen (win k)) := by
    obtain ⟨N,hU,hlim⟩ := D.windows k
    refine ⟨N,hU,?_⟩
    have he (i : ℕ) : markedWindowMetric g ((√(r (i+N)))⁻¹)
        (inv_pos.mpr (Real.sqrt_pos.mpr (D.scale_pos _))) (D.chart (i+N)) ((k:ℝ)+1) (hU i) =
        cylinderChartMetric (g₀ (i+N)) (D.chart (i+N)) (win k) (hU i) := by
      unfold markedWindowMetric cylinderChartMetric g₀
      simp only [inv_pow,Real.sq_sqrt (D.scale_pos _).le, Function.comp_def]
    simpa only [he,ancientCylinderMetric_eq (by norm_num : (-1:ℝ) < 0)] using hlim
  choose N hU hinit using hiwin
  let F k i t := cylinderChartMetric (G (i+N k) t) (D.chart (i+N k)) (win k) (hU k i)
  have hF (k i : ℕ) : RicciFlow.Geometry.IsRicciFlowOn (F k i) univ :=
    (pointedCanonicalMetric_isRicciFlow hc hs.soliton _ _ 1).localPullMetric _ _
  have hcover (x : RoundCylinder) : ∃ k, x ∈ win k := by
    obtain ⟨k,hk⟩ := exists_nat_gt |x.2|
    exact ⟨k,mem_univ _,by constructor <;> linarith [(abs_le.mp (le_refl |x.2|)).1,
      (abs_le.mp (le_refl |x.2|)).2]⟩
  have hc₀ : DifferentialGeometry.RiemannianMetricComplete (ancientCylinderMetric (-1)) := by
    rw [ancientCylinderMetric_eq (by norm_num : (-1:ℝ) < 0)]
    exact cylinderSliceMetric_complete _
  have himg := compact_images_of_round_initial_windows g₀ D.chart p (α,0) D.pointed
    (ancientCylinderMetric (-1)) hc₀ (fun k => ⟨N k,hU k,hinit k⟩)
  have ⟨hr,hrat⟩ := scale_asymptotics_of_scalar C hs hE.scalar_leading hp D.scale_pos hrR
  intro k
  refine ⟨N k,hU k,?_⟩
  intro b hb K hK j ε hε
  have hab : (-1 : ℝ) < b-1 := by linarith [hb.1]
  have hneg : b-1 < 0 := sub_neg.mpr hb.2
  let S k i : SolutionOn (I := J) (M := win k) (.closed (-1) (b-1) hab.le) :=
    RicciFlow.Geometry.toSolutionOn (F k i) _
  have hsol (k i : ℕ) : IsSolutionOn (S k i) := (hF k i).isSolutionOn_closed hab (subset_univ _)
  have hcomp (k m : ℕ) (t : ℝ) (_ : t ∈ Icc (-1) (b-1)) :
      (fun i => ((S k (i-N k)).base.metric t).restrictOpenOfSubset
        (inf_le_left : win k ⊓ win m ≤ win k)) =ᶠ[atTop]
      (fun i => ((S m (i-N m)).base.metric t).restrictOpenOfSubset
        (inf_le_right : win k ⊓ win m ≤ win m)) := by
    filter_upwards [eventually_ge_atTop (N k),eventually_ge_atTop (N m)] with i hk hm
    dsimp only [S,RicciFlow.Geometry.toSolutionOn,F,cylinderChartMetric]
    generalize_proofs
    simp only [Nat.sub_add_cancel hk,Nat.sub_add_cancel hm]
    apply localPullMetric_restrictOpenOfSubset_eq_of_comp_eq
    rfl
  have hcurv (j : ℕ) : ∃ A ≥ (0 : ℝ), ∀ m (L : Set (win m)), IsCompact L →
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-1 : ℝ) (b-1), ∀ y ∈ L,
        curvDerivNorm j ((S m i).base.metric t) y ≤ A := by
    obtain ⟨A,hA,ha⟩ :=
      curvature_on_canonical_blowdown_balls C hs hc hE.curvature D.scale_pos hr hrat hb.2 j
    refine ⟨A,hA,fun m L hL => ?_⟩
    obtain ⟨B,hB,himgB⟩ := himg _ (hL.image continuous_subtype_val)
    have hshift : Tendsto (fun i : ℕ => i + N m) atTop atTop := tendsto_add_atTop_nat _
    filter_upwards [hshift.eventually himgB,hshift.eventually (ha B hB)] with i hi hj t ht y hy
    change curvDerivNorm j (cylinderChartMetric _ _ _ (hU m i)) y ≤ _
    let ψ : win m → M := (D.chart (i+N m) : RoundCylinder → M) ∘ Subtype.val
    have hl : IsLocalDiffeomorph J I₄ ∞ ψ := fun x =>
      IsLocalDiffeomorphAt.comp (K := I₄) (M := win m) (N := RoundCylinder) (P := M)
        (isLocalDiffeomorph_subtype_val (win m) x) ((D.chart _).isLocalDiffeomorphAt J I₄ ∞
          (hU m i x.2))
    refine (curvDerivNorm_localPullMetric (G (i+N m) t) ψ hl j y).le.trans ?_
    exact hj (t+1) ⟨by linarith [ht.1],by linarith [ht.2]⟩ (D.chart _ y.val)
      (hi y.val (mem_image_of_mem _ hy))
  have hh := round_slab_convergence hab hneg win hcover S hsol
    (fun m i x a c => chartGramMatrix_joint_contMDiffOn (F m i) _
      ((hF m i).locallySmooth (-1) (mem_univ _) (b-1) (mem_univ _) hab.le).contMDiffOn x a c)
    (fun m => by simpa only [S,RicciFlow.Geometry.toSolutionOn,F,G,neg_add_cancel,
      pointedCanonicalMetric_zero] using hinit m) hcurv N hcomp k K hK j ε hε
  filter_upwards [(tendsto_add_atTop_nat (N k)).eventually hh] with i hi t ht
  have h := hi (t-1) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simpa only [S,RicciFlow.Geometry.toSolutionOn,F,G,Function.comp_apply,Nat.add_sub_cancel,
    sub_add_cancel] using h

end BryantBlueprint.SphericalEnd
