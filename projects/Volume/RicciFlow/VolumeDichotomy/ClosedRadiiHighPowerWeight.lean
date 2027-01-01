/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalCanonicalReactionLimits
import RicciFlow.VolumeDichotomy.ClosedRadiusRankOneScalarRatios
import RicciFlow.VolumeDichotomy.HighPowerBand

/-! # The canonical-coordinate high-scalar reaction sign

Source: VolumeDichotomy02.tex, §3, lem:power and eq:high-power, lines264–305.
The compact numerical engine is reused with actual ambient Ricci reaction,
scalar derivatives and original adapted-frame limits.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E M : Type*} {N : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Analysis.Convex DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Matrix Matrix.Norms.Frobenius BigOperators
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
  (hdim : Module.finrank ℝ E = 4) {o₀ : M} (hzero : BallVolumeRatioLimit g o₀ 0)
  (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
  (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
  (h17 : BamlerUnitSplitStaticStatement E N)
  (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
  (hexclude : ZeroAVRCylinderExclusionStatement hn)

include W hdim hzero κ hcompare h17 hmin hexclude

variable
  (hline : ClosedFourDimensionalStrongLimitLine E N)
  (hthree : ClosedPastThreeSplitUnitRegularity E N)
  (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
  (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
    FutureContinuousClosedTangentGeometryStatement E N)
  (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
    CMZInteriorRescalingStatement (E := E) (N := N))
  (hCN : CarrilloNiFourDimensionalStatement.{u})
  (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
  (hCV : CohnVossenSurfaceStatement.{u})

/-- Rank-one decay controls the critical boundary of the normalized scalar reaction
in the high-curvature weight. -/
theorem CandidateCanonicalLimitWitness.normalized_high_scalar_band_of_rank_one_scalar_limits
    (ratios : RankOneFrameScalarLimits g f) :
    ∃ p₀ C : ℝ, 0 < p₀ ∧ 0 < C ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∃ F : ℝ, ∀ (x : M) (T : ℝ), F ≤ f x → 4 ≤ metricScalarAt g x →
        metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) → 4 ≤ T →
        let r := highPowerReaction p (scalarRicciRatio g x - 1)
          (scalarWeightH g f T x / metricScalarAt g x ^ 2) (scalarGradientRatio g x)
        r ≤ -p/8 ∧ |r| ≤ C := by
  classical
  let : FirstCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  let S := metricScalarAt g
  let X := {z : M × ℝ // 4 ≤ S z.1 ∧ S z.1 ≤ 2*Real.sqrt (1+f z.1) ∧ S z.1 < f z.1 ∧ 4 ≤ z.2}
  let point (z : X) := z.val.1
  let time (z : X) := z.val.2
  let F (z : X) := f (point z)
  let l := comap F atTop
  have hf : Tendsto F l atTop := tendsto_comap
  have hq : Tendsto (fun z => S (point z) / F z) l (𝓝 0) :=
    scalar_ratio_tendsto_zero_of_sqrt_range hf (.of_forall fun z => by
      have := z.property.1; change 0 ≤ S z.val.1; linarith) (.of_forall fun z => z.property.2.1)
  have framed (z : X) : ∃ a : ScalarSectionalFrame g f, a.center = point z := by
    have hs := z.property.1
    have hl := z.property.2.2.1
    apply exists_scalar_sectional_frame_at_regular_point g f hdim (point z)
    · change 0 < S z.val.1
      linarith
    · have hi := hn.2.2 (point z)
      change S z.val.1 + _ = _ at hi
      change 0 < normGradSqFun g f z.val.1
      linarith
  choose v hv using framed
  have hvend : Tendsto v l (scalarScaleEnd (fun a : ScalarSectionalFrame g f => f a.center)
      (fun a => metricScalarAt g a.center)) := by
    apply tendsto_scalarScaleEnd_iff.mpr
    simpa only [hv] using And.intro hf hq
  let D (z : X) := scalarRicciRatio g (point z) - 1
  let G (z : X) := scalarGradientRatio g (point z)
  let H (z : X) := normalizedHighPowerH (time z) (S (point z))
    (scalarLaplacianRatio g (point z)) (scalarRicciRatio g (point z))
  obtain ⟨B, hB, hquot⟩ := W.signed_uniform_scalar_quotient_bounds hdim hzero κ
    hcompare h17 hmin hexclude
  obtain ⟨K, hK⟩ := W.horizontal_sectional_uniform_bound_of_closed_regularity hdim hzero κ
    hcompare h17 hmin hexclude
  have hbounds : ∀ᶠ z in l, |D z| ≤ 4*B+2 ∧ |H z| ≤ 4*B+2 ∧ |G z| ≤ 4*B+2 := by
    filter_upwards [hvend.eventually hquot] with z hz
    rw [hv] at hz
    have hs := z.property.1
    have ht := z.property.2.2.2
    have hH := abs_normalizedHighPowerH_le (S := S (point z)) (T := time z) hs ht hz.1 hz.2.2
    have hD := abs_sub (scalarRicciRatio g (point z)) 1
    rw [abs_one] at hD
    exact ⟨by dsimp [D]; linarith [hz.2.2], by dsimp [H]; linarith, by dsimp [G]; linarith [hz.2.1]⟩
  have limits (z : ℕ → X) (hz : Tendsto z atTop l) (d h a : ℝ)
      (hd : Tendsto (D ∘ z) atTop (𝓝 d)) (hh : Tendsto (H ∘ z) atTop (𝓝 h))
      (ha : Tendsto (G ∘ z) atTop (𝓝 a)) : d ≤ 0 ∧ (d = 0 → 3/8 ≤ h ∧ a = 0) := by
    let box : Set (Matrix (Fin 3) (Fin 3) ℝ) := (Icc (-K) K).matrix
    have hbox : ∀ᶠ n in atTop, (v (z n)).matrix ∈ box :=
      ((hvend.comp hz).eventually hK).mono fun n hn i j => abs_le.mp (hn i j)
    obtain ⟨A, _, k, hk, hA⟩ :=
      (isCompact_Icc.matrix : IsCompact box).tendsto_subseq' hbox.frequently
    let seq (n : ℕ) := v (z (k n))
    have hz' := hz.comp hk.tendsto_atTop
    obtain ⟨hf', hq'⟩ := tendsto_scalarScaleEnd_iff.mp (hvend.comp hz')
    have hm : A ∈ horizontalSectionalLimits g f :=
      mem_sectionalClusterSet_iff.mpr ⟨seq, hf', hq', hA⟩
    have hsign := W.reaction_cylindrical_defect hdim hzero κ hcompare h17 hmin hexclude hm
    have hri := W.reaction_ambient_ricci_limit hdim hzero κ hcompare h17 hmin
      hexclude seq hA hf' hq'
    have hd' : Tendsto (fun n => scalarRicciRatio g (seq n).center - 1) atTop (𝓝 d) := by
      simpa only [seq, hv, Function.comp_def, D] using hd.comp hk.tendsto_atTop
    have he := tendsto_nhds_unique hd' hri
    refine ⟨by linarith [hsign.1], ?_⟩
    intro hd₀
    have hrank := hsign.2.mp (by linarith : A.trace^2 - (A*A).trace = 0)
    obtain ⟨hgrad,hlap⟩ := ratios seq hA hrank
      hf' hq'
    let y (n : ℕ) := point (z (k n))
    have hL : Tendsto (fun n => scalarLaplacianRatio g (y n)) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).2
      simpa only [Function.comp_def, y, seq, hv, scalarLaplacianRatio, abs_div, abs_sq] using hlap
    have hR : Tendsto (fun n => scalarRicciRatio g (y n)) atTop (𝓝 1) := by
      simpa only [seq, hv, y, hd₀, zero_add, sub_add_cancel] using hd'.add_const 1
    refine ⟨normalizedHighPowerH_limit_lower (fun n => (z (k n)).property.1)
      (fun n => (z (k n)).property.2.2.2) hL hR (hh.comp hk.tendsto_atTop), ?_⟩
    apply tendsto_nhds_unique (ha.comp hk.tendsto_atTop)
    simpa only [seq, hv, Function.comp_def, G, scalarGradientRatio] using hgrad
  obtain ⟨p₀, C, hp₀, hC, hend⟩ := highPowerReaction_along_bounded_data D H G hbounds limits
  refine ⟨p₀, C, hp₀, hC, ?_⟩
  intro p hp hp'
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_comap.mp (hend p hp hp'))
  refine ⟨max b 128, ?_⟩
  intro x T hx hs hcut ht
  have hfpos : 0 < f x := by linarith [(le_max_right b 128).trans hx]
  have hratio := scalar_ratio_le_of_sqrt_range (S := S x) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num; linarith [(le_max_right b 128).trans hx] : max 1 (32/(1/2:ℝ)^2) ≤ f x) hcut
  have hlt : S x < f x := (div_lt_one hfpos).mp (by linarith)
  let z : X := ⟨(x,T), hs, hcut, hlt, ht⟩
  have hpair := hb (f x) ((le_max_left b 128).trans hx) z rfl
  have hH := scalarWeightH_div_eq_normalizedHighPowerH hn T x (by linarith)
  simpa only [D, H, G, z, S, point, time, scalarRicciRatio, scalarLaplacianRatio,
    hH, mul_div_assoc] using hpair

include hline hthree hsmooth hgeometry hCMZ hCN hex hCV in
/-- The actual normalized high-scalar reaction has a negative margin,
uniform in temperature; canonical rank-one capture supplies the equality case. -/
theorem CandidateCanonicalLimitWitness.normalized_high_scalar_band_of_closed_radius_theorems :
    ∃ p₀ C : ℝ, 0 < p₀ ∧ 0 < C ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∃ F : ℝ, ∀ (x : M) (T : ℝ), F ≤ f x → 4 ≤ metricScalarAt g x →
        metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) → 4 ≤ T →
        let r := highPowerReaction p (scalarRicciRatio g x - 1)
          (scalarWeightH g f T x / metricScalarAt g x ^ 2) (scalarGradientRatio g x)
        r ≤ -p/8 ∧ |r| ≤ C := by
  apply W.normalized_high_scalar_band_of_rank_one_scalar_limits
    hdim hzero κ hcompare h17 hmin hexclude _
  exact W.rank_one_scalar_ratios_of_closed_flow_radius_theorems
    hdim hzero κ hcompare h17 hmin hexclude hline hthree hsmooth hgeometry hCMZ hCN hex hCV

/-- Above the switching range the scalar power has the required sign, uniformly
over the original frames and temperatures. -/
theorem CandidateCanonicalLimitWitness.high_power_scalar_weight_of_rank_one_scalar_limits
    (ratios : RankOneFrameScalarLimits g f) :
    ∃ p₀ C : ℝ, 0 < p₀ ∧ 0 < C ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∃ F : ℝ, ∀ (h : ℝ → ℝ) (c : ℝ), 0 < c → (∀ s ≥ 3, h s = c*s^(-p)) →
        ∀ (x : M) (T : ℝ), F ≤ f x → 4 ≤ metricScalarAt g x →
          metricScalarAt g x ≤ 2*Real.sqrt (1+f x) → 4 ≤ T →
          let S := metricScalarAt g x
          let scale := h S * (S/2) * S
          scalarWeightDensity g f h T x ≤ -(p/8)*scale ∧
            |scalarWeightDensity g f h T x| ≤ C*scale := by
  obtain ⟨p₀, C, h₀, hC, hband⟩ := W.normalized_high_scalar_band_of_rank_one_scalar_limits
    hdim hzero κ hcompare h17 hmin hexclude ratios
  refine ⟨p₀, C, h₀, hC, ?_⟩
  intro p hp hp₀
  obtain ⟨F, hF⟩ := hband p hp hp₀
  refine ⟨F, ?_⟩
  intro h c hc htail x T hx hs hcut ht S scale
  have hS : 0 < S := by change 0 < metricScalarAt g x; linarith
  have hpow : h =ᶠ[𝓝 S] fun s => c*s^(-p) :=
    (lt_mem_nhds (show 3 < S by dsimp [S]; linarith)).mono (fun s h => htail s h.le)
  have hnrm := scalarWeightDensity_div_eq_highPowerReaction hn h T x hS hc hpow
  have hscale : 0 < scale := by
    dsimp only [scale]
    rw [hpow.eq_of_nhds]
    positivity
  have he : (2*normSq0S g x 2 (metricRicciAt g x) - S^2) / S^2 =
      scalarRicciRatio g x - 1 := by
    rw [sub_div, div_self (ne_of_gt (sq_pos_of_pos hS)), scalarRicciRatio, mul_div_assoc]
  change scalarWeightDensity g f h T x / scale = highPowerReaction p
    ((2*normSq0S g x 2 (metricRicciAt g x) - S^2) / S^2) _ _ at hnrm
  rw [he] at hnrm
  have hbound := hF x T hx hs hcut ht
  change highPowerReaction p (scalarRicciRatio g x - 1) _ _ ≤ _ ∧ _ at hbound
  change _ ≤ -p/8 ∧ |_| ≤ C at hbound
  simp only [scalarGradientRatio] at hbound
  rw [← hnrm] at hbound
  refine ⟨(div_le_iff₀ hscale).mp (by simpa only [neg_div] using hbound.1), ?_⟩
  have habs := hbound.2
  rw [abs_div, abs_of_pos hscale] at habs
  exact (div_le_iff₀ hscale).mp habs

include hline hthree hsmooth hgeometry hCMZ hCN hex hCV in
/-- Lemma power on the original shrinker from canonical coordinates:
the same potential threshold works for all T≥4 and every multiplier with
the prescribed power tail. -/
theorem CandidateCanonicalLimitWitness.high_power_scalar_weight_of_closed_radius_theorems :
    ∃ p₀ C : ℝ, 0 < p₀ ∧ 0 < C ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∃ F : ℝ, ∀ (h : ℝ → ℝ) (c : ℝ), 0 < c → (∀ s ≥ 3, h s = c*s^(-p)) →
        ∀ (x : M) (T : ℝ), F ≤ f x → 4 ≤ metricScalarAt g x →
          metricScalarAt g x ≤ 2*Real.sqrt (1+f x) → 4 ≤ T →
          let S := metricScalarAt g x
          let scale := h S * (S/2) * S
          scalarWeightDensity g f h T x ≤ -(p/8)*scale ∧
            |scalarWeightDensity g f h T x| ≤ C*scale := by
  apply W.high_power_scalar_weight_of_rank_one_scalar_limits
    hdim hzero κ hcompare h17 hmin hexclude _
  exact W.rank_one_scalar_ratios_of_closed_flow_radius_theorems
    hdim hzero κ hcompare h17 hmin hexclude hline hthree hsmooth hgeometry hCMZ hCN hex hCV

end RicciFlow.VolumeDichotomy
