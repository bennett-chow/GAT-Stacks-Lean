/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.UniformStrongCovariantHeatRestart
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatPaste
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatSlice
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatTrace
import RicciFlow.Analysis.Parabolic.TimeL2Inclusion
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.StrongBackwardIdentification

/-! Strong connection heat evolution on the entire compact time interval, by finitely
many restarts with the continuous natural trace. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private theorem exists_of_uniform_step
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank)
    (n : ℕ) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hstep : ∀ z T : ℝ, z ∈ Icc 0 b → 0 < T → T ≤ δ → z + T ≤ b →
      ∀ w : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ),
      ∃! p, IsStrongCovariantHeatSolution q (fun t => g (z + t)) rank (fun t => V (z + t)) n T w p)
    (u0 : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)) :
    ∃ p, IsStrongCovariantHeatSolution q g rank V n b u0 p := by
  obtain ⟨N, hN⟩ := exists_nat_gt (b / δ)
  have hNpos : 0 < N := by exact_mod_cast ((div_pos hb hδ).trans hN)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  let d := b / (N : ℝ)
  have hd : 0 < d := div_pos hb hNr
  have hNd : (N : ℝ) * d = b := by dsimp only [d]; field_simp
  have hdδ : d ≤ δ := by
    have hp := (div_lt_iff₀ hδ).mp hN
    apply (div_le_iff₀ hNr).mpr
    nlinarith
  have hgrid (k : ℕ) (hk : k ≤ N) : (k : ℝ) * d ∈ Icc 0 b := by
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
    exact ⟨mul_nonneg (Nat.cast_nonneg k) hd.le,
      (mul_le_mul_of_nonneg_right hk' hd.le).trans_eq hNd⟩
  have hbuild (k : ℕ) : 0 < k → k ≤ N →
      ∃ p, IsStrongCovariantHeatSolution q g rank V n ((k : ℝ) * d) u0 p := by
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hkN
      by_cases hk0 : k = 0
      · subst k
        have hdb : d ≤ b := by simpa only [Nat.cast_one, one_mul] using (hgrid 1 hkN).2
        rw [show ((0 + 1 : ℕ) : ℝ) * d = d by norm_num]
        simpa only [zero_add] using
          (hstep 0 d ⟨le_rfl, hb.le⟩ hd hdδ (by simpa only [zero_add] using hdb) u0).exists
      · have hk : 0 < k := Nat.pos_of_ne_zero hk0
        have hkN' : k ≤ N := (Nat.le_succ k).trans hkN
        obtain ⟨p, hp⟩ := ih hk hkN'
        have hkd : 0 < (k : ℝ) * d := mul_pos (by exact_mod_cast hk) hd
        obtain ⟨v, _, _, hv, _⟩ := hp.exists_continuous_trace hkd
        have hnext : (k : ℝ) * d + d ≤ b := by
          have h := (hgrid (k + 1) hkN).2
          push_cast at h
          nlinarith
        obtain ⟨r, hr, _⟩ := hstep ((k : ℝ) * d) d (hgrid k hkN') hd hdδ hnext (v ((k : ℝ) * d))
        have hjoin : r.1.initial = p.1.toFun ((k : ℝ) * d) :=
          hr.initial_trace.trans (hv _ ⟨hkd.le, le_rfl⟩)
        have hpaste := hp.paste hkd.le hd.le hr hjoin
        have heq : (k : ℝ) * d + d = ((k + 1 : ℕ) : ℝ) * d := by push_cast; ring
        have hex : ∃ p, IsStrongCovariantHeatSolution q g rank V n ((k : ℝ) * d + d) u0 p :=
          ⟨_, hpaste⟩
        rwa [heq] at hex
  have h := hbuild N hNpos le_rfl
  rwa [hNd] at h

private theorem eq_of_uniform_step
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank)
    (n : ℕ) {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hstep : ∀ z T : ℝ, z ∈ Icc 0 b → 0 < T → T ≤ δ → z + T ≤ b →
      ∀ w : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ),
      ∃! p, IsStrongCovariantHeatSolution q (fun t => g (z + t)) rank (fun t => V (z + t)) n T w p)
    {u0 : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)}
    {p r : timeH1 (TensorHs q 0 rank (n : ℝ)) b ×
      timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b}
    (hp : IsStrongCovariantHeatSolution q g rank V n b u0 p)
    (hr : IsStrongCovariantHeatSolution q g rank V n b u0 r) : p = r := by
  obtain ⟨v, _, _, hv, _⟩ := hp.exists_continuous_trace hb
  obtain ⟨w, _, _, hw, _⟩ := hr.exists_continuous_trace hb
  have hzero : p.1.toFun 0 = r.1.toFun 0 := by
    rw [timeH1.toFun_zero, timeH1.toFun_zero, hp.initial_trace, hr.initial_trace]
  have hcurve : ∀ t ∈ Icc 0 b, p.1.toFun t = r.1.toFun t := by
    apply eqOn_of_step hδ hzero
    intro z hz hzr y hy
    by_cases hzb : z = b
    · have hyz : y = z := by
        have hyb := hy.2.trans (min_le_left _ _)
        linarith [hy.1]
      simpa only [hyz] using hzr
    · have hzlt : z < b := lt_of_le_of_ne hz.2 hzb
      let d := min b (z + δ)
      have hzd : z < d := lt_min hzlt (by linarith)
      have hdb : d ≤ b := min_le_left _ _
      have hTd : d - z ≤ δ := by have h := min_le_right b (z + δ); dsimp only [d]; linarith
      have hzend : z + (d - z) ≤ b := by simpa only [add_sub_cancel] using hdb
      have hdata : v z = w z := by
        apply tensorHsInclusion_injective
          (by exact_mod_cast Nat.le_add_right n 1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
        rw [hv z hz, hw z hz]
        exact hzr
      have hps := hp.slice hz.1 hdb (hv z hz).symm
      have hrs := hr.slice hz.1 hdb (hw z hz).symm
      rw [← hdata] at hrs
      obtain ⟨s, _, huniq⟩ := hstep z (d - z) hz (sub_pos.mpr hzd) hTd hzend (v z)
      have heq := (huniq _ hps).trans (huniq _ hrs).symm
      have hyt : y - z ∈ Icc 0 (d - z) :=
        ⟨sub_nonneg.mpr hy.1, sub_le_sub_right hy.2 z⟩
      have hfun := congrArg (fun a => a.1.toFun (y - z)) heq
      rw [timeH1.slice_toFun p.1 z d hz.1 hdb hyt,
        timeH1.slice_toFun r.1 z d hz.1 hdb hyt] at hfun
      simpa only [add_sub_cancel] using hfun
  have hlow : timeH1.toTimeL2 _ b p.1 = timeH1.toTimeL2 _ b r.1 := by
    apply Lp.ext
    filter_upwards [coeFn_ofContinuousOn p.1.continuousOn_toFun,
      coeFn_ofContinuousOn r.1.continuousOn_toFun,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t hp' hr' ht
    change p.1.toFunL2 t = p.1.toFun t at hp'
    change r.1.toFunL2 t = r.1.toFun t at hr'
    change p.1.toFunL2 t = r.1.toFunL2 t
    rw [hp', hr']
    exact hcurve t ht
  have hfield : p.2 = r.2 :=
    timeL2Inclusion_injective
      (by exact_mod_cast Nat.le_add_right n 2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
      (hp.field_eq.trans (hlow.trans hr.field_eq.symm))
  have hderiv : p.1.deriv = r.1.deriv := by
    apply Lp.ext
    filter_upwards [hp.equation, hr.equation] with t hp' hr'
    rw [hp', hr', hfield]
  exact Prod.ext (timeH1.ext (hp.initial_trace.trans hr.initial_trace.symm) hderiv) hfield

/-- A smooth metric and potential family on a compact time interval constructs a unique
strong solution of the actual connection heat equation on that entire interval, at
every nonnegative integer Sobolev order. The datum lies in the natural trace
space; the reference metric is arbitrary. -/
theorem exists_unique_strong_covariant_heat_solution
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b)) (n : ℕ)
    (q : SmoothRiemannianMetric I M) (u0 : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)) :
    ∃! p, IsStrongCovariantHeatSolution q g rank V n b u0 p := by
  obtain ⟨δ, hδ, _, hstep⟩ := exists_uniform_strong_covariant_heat_restart_time g rank V hb hg hV n
  have hs := fun z T hz hT hTδ hzT => hstep z T hz hT hTδ hzT q
  obtain ⟨p, hp⟩ := exists_of_uniform_step q g rank V n hb hδ hs u0
  exact ⟨p, hp, fun r hr => eq_of_uniform_step q g rank V n hb hδ hs hr hp⟩

end RicciFlow.Analysis.Heat
