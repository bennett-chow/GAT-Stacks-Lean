/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.PointedEvolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.SpacetimeJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.PointedWindowSelection

/-! # Pointed smooth convergence to the shrinking three-cylinder on [0,1)

Time-independent spatial charts exhaust the whole cylinder and send the same
marked point to each prescribed basepoint. All ordinary spacetime derivatives
of the pulled-back Gram matrices converge uniformly on compact coordinate
regions and on every closed pre-extinction time slab, including time zero.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
private abbrev win (k : ℕ) := cylinderWindow ((k : ℝ) + 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]

/-- Pointed smooth convergence of a sequence of evolving metrics in a single
time-independent gauge on each member, modeled on the round cylinder with
spherical coefficient `4(1−t)` and unit axial coefficient. -/
def HasPointedSmoothCylinderLimit (G : ℕ → ℝ → SmoothRiemannianMetric I₄ M)
    (p : ℕ → M) (α : RoundLink) : Prop :=
  ∃ Φ : ℕ → PartialDiffeomorph J I₄ RoundCylinder M ∞,
    (∀ n, Φ n (α,0) = p n) ∧ (∀ n, (α,0) ∈ (Φ n).source) ∧
    (∀ K : Set RoundCylinder, IsCompact K → ∀ᶠ n in atTop, K ⊆ (Φ n).source) ∧
    ∀ k : ℕ, ∃ N : ℕ, ∃ hU : ∀ n, (win k : Set RoundCylinder) ⊆ (Φ (n+N)).source,
      ∀ b ∈ Ioo (0 : ℝ) 1, ∀ z : win k, ∀ i j : Fin (Module.finrank ℝ (Euc 4)),
        ∀ O K : Set (Euc 4), IsOpen O → IsCompact K → O ⊆ K →
        K ⊆ (extChartAt roundCylinderEuclideanModel z).target → ∀ q : ℕ,
        TendstoUniformlyOn
          (fun n => iteratedFDerivWithin ℝ q (fun v : ℝ × Euc 4 =>
            cylinderChartGram (win k) (cylinderChartMetric (G (n+N) v.1)
              (Φ (n+N)) (win k) (hU n)) z i j v.2) (Icc 0 b ×ˢ O))
          (iteratedFDerivWithin ℝ q (fun v : ℝ × Euc 4 =>
            cylinderChartGram (win k) ((ancientCylinderMetric (v.1-1)).restrictOpen (win k))
              z i j v.2) (Icc 0 b ×ˢ O)) atTop (Icc 0 b ×ˢ O)

variable [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {p : ℕ → M} {r : ℕ → ℝ} {α : RoundLink} (D : PointedCylinderWindowLimit g p r α)
  (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
  (hc : DifferentialGeometry.RiemannianMetricComplete g) (hE : IntrinsicSphericalEndEstimates C)

include hE in
/-- The full time-zero marking gives full pointed spacetime convergence through
the initial slice to the unique shrinking cylinder. -/
theorem PointedCylinderWindowLimit.pointed_smooth_canonical_limit
    (hp : Tendsto (fun n => f (p n)) atTop atTop)
    (hrR : Tendsto (fun n => r n * metricScalarAt g (p n)) atTop (𝓝 (3 / 2 : ℝ))) :
    HasPointedSmoothCylinderLimit
      (fun n => pointedCanonicalMetric hc hs.soliton (r n) (D.scale_pos n)) p α := by
  classical
  choose N hU hconv using D.canonical_convergence C hs hc hE hp hrR
  let o : RoundCylinder := (α,0)
  choose P hP hPo using fun n => exists_pointed_chart o (p n)
  let Φ n := if o ∈ (D.chart n).source then D.chart n else P n
  have hfix (k n : ℕ) : Φ (n+N k) = D.chart (n+N k) := by
    have hpos : 0 < (k:ℝ)+1 := by positivity
    exact ite_eq_left (hU k n (show o ∈ win k from
      ⟨mem_univ _,neg_lt_zero.mpr hpos,hpos⟩))
  have hU' (k n : ℕ) : (win k : Set RoundCylinder) ⊆ (Φ (n+N k)).source :=
    (hfix k n).symm ▸ hU k n
  refine ⟨Φ,?_,?_,?_,?_⟩
  · intro n
    dsimp only [Φ]
    split_ifs <;> first | exact D.pointed n | exact hPo n
  · intro n
    dsimp only [Φ]
    split_ifs with h
    · exact h
    · exact hP n
  · intro K hK
    obtain ⟨T,hT⟩ := hK.bddAbove_image (continuous_snd.norm.continuousOn)
    obtain ⟨k,hk⟩ := exists_nat_gt T
    have hwin : K ⊆ win k := by
      intro x hx
      have h := hT (mem_image_of_mem _ hx)
      change |x.2| ≤ T at h
      exact ⟨mem_univ _,by constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]⟩
    filter_upwards [eventually_ge_atTop (N k)] with i hi
    exact hwin.trans (by simpa only [Nat.sub_add_cancel hi] using hU' k (i-N k))
  · intro k
    refine ⟨N k,hU' k,?_⟩
    intro b hb z i j O K hO hK hOK hKt q
    let G n t := cylinderChartMetric (pointedCanonicalMetric hc hs.soliton (r (n+N k))
      (D.scale_pos _) t) (D.chart (n+N k)) (win k) (hU k n)
    have hF (n : ℕ) : RicciFlow.Geometry.IsRicciFlowOn (G n) univ := by
      have h := pointedCanonicalMetric_isRicciFlow hc hs.soliton _ (D.scale_pos (n+N k)) 0
      simp only [add_zero] at h
      exact h.localPullMetric _ _
    have hh := round_window_full_spacetime_jets hb.1 (d := -1) (by linarith [hb.2]) (win k) G
      (fun n => (hF n).isSolutionOn_closed (by linarith [hb.1]) (subset_univ _))
      ((ancientCylinderMetric (-1)).restrictOpen (win k))
      (by simpa only [zero_add,sub_eq_add_neg] using hconv k b hb)
      z i j hO hK hOK hKt q
    simpa only [sub_eq_add_neg,G,hfix] using hh

end BryantBlueprint.SphericalEnd
