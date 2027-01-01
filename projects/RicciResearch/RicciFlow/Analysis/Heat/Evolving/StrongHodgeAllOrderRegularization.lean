/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeRegularization

/-! Arbitrarily high spatial Sobolev regularity after positive time for
an actual strong Hodge solution with only natural finite-order initial data. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Every finite Sobolev order is continuously realized on each closed
positive-time slab by the same actual Hodge evolution. No smoothness of
the initial datum is assumed. -/
theorem IsStrongHodgeSolution.exists_continuous_trace_order
    {g : ℝ → SmoothRiemannianMetric I M} {b : ℝ}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)
    {q : SmoothRiemannianMetric I M} {n : ℕ}
    {u0 : TensorHs q 0 1 ((n + 1 : ℕ) : ℝ)}
    {p : timeH1 (TensorHs q 0 1 (n : ℝ)) b ×
      timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) b}
    (hp : IsStrongHodgeSolution q g n b u0 p)
    (k : ℕ) {a : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ v : ℝ → TensorHs q 0 1 ((n + k + 1 : ℕ) : ℝ),
      ContinuousOn v (Icc a b) ∧
      ∀ r ∈ Icc a b, tensorHsInclusion
        (by exact_mod_cast (show n ≤ n + k + 1 by omega) :
          (n : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ)) (v r) = p.1.toFun r := by
  induction k generalizing g b n a with
  | zero =>
    obtain ⟨v, hv, _, hlink, _⟩ := hp.exists_continuous_trace (ha.trans_le hab)
    refine ⟨v, hv.mono (fun r hr => ⟨ha.le.trans hr.1, hr.2⟩), ?_⟩
    intro r hr
    exact hlink r ⟨ha.le.trans hr.1, hr.2⟩
  | succ k ih =>
    obtain ⟨c, hc, w, p', hp', heq⟩ := hp.exists_higher_order_slice hg hflow ha hab
    have hmap : MapsTo (fun r => c + r) (Icc 0 (b - c)) (Icc 0 b) := by
      intro r hr
      constructor <;> linarith [hr.1, hr.2, hc.1]
    have hg' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun z : M × ℝ => (⟨z.1, (g (c + z.2)).inner z.1⟩ :
          TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
            (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
        (univ ×ˢ Icc 0 (b - c)) :=
      hg.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.add contMDiffOn_snd))
        (fun _ hz => ⟨hz.1, hmap hz.2⟩)
    have hf' : ∀ r ∈ Icc 0 (b - c), ∀ x (v w : TangentSpace I x),
        HasDerivWithinAt (fun a => (g (c + a)).inner x v w)
          (-2 * ricciTensor (g (c + r)) x v w) (Icc 0 (b - c)) r := by
      intro r hr x v w
      have hd := (hflow (c + r) (hmap hr) x v w).comp r
        ((hasDerivWithinAt_id r (Icc 0 (b - c))).const_add c) hmap
      simpa only [Function.comp_def, id_eq, mul_one] using! hd
    obtain ⟨v, hv, hlink⟩ := ih hg' hf' hp' (sub_pos.mpr hc.2) (sub_le_sub_right hab c)
    let J := tensorHsInclusion (g := q) (r := 0) (s := 1)
      (by exact_mod_cast (show n + (k + 1) + 1 ≤ n + 1 + k + 1 by omega) :
        ((n + (k + 1) + 1 : ℕ) : ℝ) ≤ ((n + 1 + k + 1 : ℕ) : ℝ))
    have hmem {r : ℝ} (hr : r ∈ Icc a b) : r - c ∈ Icc (a - c) (b - c) :=
      ⟨sub_le_sub_right hr.1 c, sub_le_sub_right hr.2 c⟩
    refine ⟨fun r => J (v (r - c)), J.continuous.comp_continuousOn
      (hv.comp (continuousOn_id.sub continuousOn_const) (fun _ hr => hmem hr)), ?_⟩
    intro r hr
    have htime : r - c ∈ Icc 0 (b - c) := ⟨by linarith [hr.1, hc.2], (hmem hr).2⟩
    have he := congrArg (fun z => z.1.toFun (r - c)) heq
    rw [strongHodgeInclusion_toFun q (Nat.le_succ n) (b - c) p' htime,
      timeH1.slice_toFun p.1 c b hc.1.le le_rfl htime,
      show c + (r - c) = r by ring] at he
    change tensorHsInclusion _ (tensorHsInclusion _ (v (r - c))) = _
    rw [← tensorHsInclusion_trans_apply]
    calc
      _ = tensorHsInclusion
          (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
          (tensorHsInclusion (by exact_mod_cast (show n + 1 ≤ n + 1 + k + 1 by omega) :
            ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + k + 1 : ℕ) : ℝ)) (v (r - c))) :=
        tensorHsInclusion_trans_apply _ _ _
      _ = _ := by rw [hlink (r - c) (hmem hr)]; exact he

end RicciFlow.Analysis.Heat
