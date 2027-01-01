/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSourceHessianAction
import OriginalCoreExhaustionSources

/-! # Compact sources for the prescribed heat and row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- One choice of heat paths for smooth compact data serves all
proper endpoints and every coherent pole. The prescribed propagator
and the regular clock paths are identified on these data. -/
def nativeCompactHessianActionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a r T : ℝ), a ≤ r →
    ∀ {X : Type*} [MetricSpace X] (G : Set X) (j : G → M)
      (k : X → Lp ℝ 2 (riemannianVolumeMeasure II M (S.family.metric r))),
    nativeRegularClock S G j r T k →
    ∀ P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ,
      (∀ b ∈ Ioo r T, nativeForcingSlab S r b T ∧ nativeForcingHeat S r b T P) →
      ∃ u : (M →ᵇ ℝ) → ℝ → C^∞⟮II, M; ℝ⟯,
        ∀ f : M →ᵇ ℝ, HasCompactSupport f → ContMDiff II 𝓘(ℝ) ∞ f →
        nativeInteriorHeat S r T (u f) ∧ (∀ x, u f r x = f x) ∧
        ContinuousOn (fun p : ℝ × M => u f p.1 p.2) (Ico r T ×ˢ (univ : Set M)) ∧
        (∀ b ∈ Ioo r T, ∀ x, u f b x = P r b f x ∧ |u f b x| ≤ ‖f‖) ∧
        ∀ ν, nativeFixedPoleHeat a T ν P → ∀ b ∈ Ioo r T,
          nativeSourceHessianBound S ν (u f) r b

local notation "Sc" => C^∞⟮II, M; ℝ⟯

private lemma source_agreement {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {s T B : ℝ} {P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ}
    (hg : ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P)
    (u : ℝ → Sc) (hu : nativeInteriorHeat S s T u)
    (hct : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Ico s T ×ˢ (univ : Set M)))
    (hb : ∀ t ∈ Ioo s T, ∀ x, |u t x| ≤ B)
    (h : M →ᵇ ℝ) (hh : ∀ x, u s x = h x) :
    ∀ t ∈ Ioo s T, ∀ x, u t x = P s t h x := by
  intro t ht x
  symm
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  have hsb := ht.1.trans htb
  obtain ⟨v, hv, hc, hi, he, C, hC⟩ :=
    (hg b ⟨hsb, hbT⟩).2 s ⟨le_rfl, hsb⟩ h (u s) (fun y => (hh y).symm)
  have hu' : nativeContinuousHeat S s b (fun z y => u z y) := by
    have hsub : Ioo s b ⊆ Ioo s T := Ioo_subset_Ioo_right hbT.le
    refine ⟨hct.mono (prod_mono_left (Ico_subset_Ico_right hbT.le)),
      ⟨u, ?_, fun _ _ _ => rfl⟩, ?_⟩
    · exact ⟨hu.1.mono (prod_mono_left hsub), fun z hz => hu.2 z (hsub hz)⟩
    exact fun w hw => ⟨B, fun z hz => hb z (hsub ⟨hz.1, hz.2.trans_lt hw.2⟩)⟩
  have hv' : nativeContinuousHeat S s b (fun z y => v z y) := by
    have hk : Ioo s b ⊆ Ioo s T := Ioo_subset_Ioo_right hbT.le
    exact ⟨hc.mono (prod_mono_left Ico_subset_Icc_self),
      ⟨v, ⟨hv.1.mono (prod_mono_left hk), fun z hz => hv.2 z (hk hz)⟩, fun _ _ _ => rfl⟩,
      fun w hw => ⟨C, fun z hz => hC z ⟨hz.1, hz.2.trans hw.2.le⟩⟩⟩
  have hsl (w) (hw : w ∈ Ioo s b) : nativeForcingSlab S s w b := by
    obtain ⟨hreg, hlog⟩ := (hg w ⟨hw.1, hw.2.trans hbT⟩).1
    exact ⟨(Ico_subset_Ico_right hbT.le).trans hreg, hlog⟩
  have ha := (native_continuous_heat_trace S hS s b hsl).2
  have ht' : t ∈ Ico s b := ⟨ht.1.le, htb⟩
  rw [← he t ⟨ht.1, htb.le⟩ x]
  exact le_antisymm (((ha _ hv').2.2 _ hu').2 (fun y => (hi y).le) t ht' x)
    (((ha _ hu').2.2 _ hv').2 (fun y => (hi y).ge) t ht' x)

/-- Construct the three scalar paths from the same regular clock.
Identify the heat on the datum and its initial gradient square by
comparison with the prescribed propagator, before using coherence. -/
theorem native_compact_hessian_action {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompactHessianActionContract S := by
  intro hS α s T ha X _ G j k hclock P hp
  obtain ⟨_, hs', hg, hsl, hμ, A, L, u, hL, hu, he, h0, _⟩ := hclock
  let μ := riemannianVolumeMeasure II M (S.family.metric s)
  have hm (f : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) :=
    native_heat_moment μ (A r) (hL r h').1 (L r z) ((hL r h').2 z) f
  have hbound (f : M →ᵇ ℝ) (r : ℝ) (h' : r ∈ Ioo s T) (z : M) : |u f r z| ≤ ‖f‖ := by
    rw [he f r h']
    exact (hm f r h' z).2.1
  have hag (f : M →ᵇ ℝ) (hf : HasCompactSupport f) (h : ContMDiff II 𝓘(ℝ) ∞ f) :=
    source_agreement S hS hp (u f) (hu f) (h0 f hf h).2 (hbound f) f (h0 f hf h).1
  refine ⟨u, ?_⟩
  intro a hh hd
  obtain ⟨hi, hct⟩ := h0 a hh hd
  refine ⟨hu a, hi, hct, fun b hb x => ⟨hag a hh hd b hb x, hbound a b hb x⟩, ?_⟩
  let h : Sc := ⟨a, hd⟩
  let g := S.family.metric s
  let w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨_, normGradSqFun_contMDiff g h.contMDiff⟩
  have hw : HasCompactSupport w := by
    apply HasCompactSupport.of_support_subset_isCompact hh
    intro x hx
    by_contra hn
    apply hx
    change x ∉ tsupport (⇑h) at hn
    change normGradSqFun g h x = 0
    rw [normGradSqFun_def, gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp hn)]
    simp
  let c : M →ᵇ ℝ := ⟨⟨w, w.contMDiff.continuous⟩,
    Metric.isBounded_range_iff.mp (hw.isCompact_range w.contMDiff.continuous).isBounded⟩
  have hw' : u a s = h := by
    ext x
    exact hi x
  have hj (r : ℝ) (h' : r ∈ Ioo s T) (z : M) : u a r z ^ 2 ≤ u (a * a) r z := by
    rw [he a r h', he (a * a) r h']
    exact (hm a r h' z).1
  have hdom (b : ℝ) (hb : b ∈ Ioo s T) (x : M) :
      normGradSqFun (S.family.metric b) (u a b) x ≤ P s b c x := by
    obtain ⟨hl, C, hC, hr⟩ := hsl b hb
    have start (f : M →ᵇ ℝ) (hc : HasCompactSupport f)
        (hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) : nativeCompactStart S s b T ⟨f, hd⟩ (u f) := by
      obtain ⟨hv, ht'⟩ := h0 f hc hd
      refine ⟨hc, hu f, ht'.mono ?_, hv, ‖f‖, fun r h' =>
        hbound f r ⟨h'.1, h'.2.trans_lt hb.2⟩⟩
      exact fun _ h' => ⟨⟨h'.1.1, h'.1.2.trans_lt hb.2⟩, h'.2⟩
    have h2 : HasCompactSupport (⇑(a * a)) := hh.mul_right (f' := (h : M → ℝ))
    rw [← hag c hw w.contMDiff b hb x]
    exact (native_log_sandwich S hS s b T hb.1 hb.2 hs' hg hl C hC hr h
      (u a) (u (a * a)) (u c) (start a hh hd) (start _ h2 (h * h).contMDiff)
      (start c hw w.contMDiff) hj ‖a‖ (norm_nonneg _) (hbound a) x).2.2
  intro ν hν b hb
  refine native_source_hessian_action S hS α T s b ν P hν ha hb.1 hb.2 (hp b hb).1
    (hp b hb).2 (u a) (hu a) c ?_ (fun t ht => hdom t ⟨ht.1, ht.2.trans_lt hb.2⟩)
  intro x
  rw [hw']
  rfl

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_compact_hessian_action))

end DifferentialGeometry.PDE.RicciFlow
end
