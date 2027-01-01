/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNetDiameter
import OriginalIntrinsicMajorantSources

/-! # The quotient from the same coherent physical rows -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The uniform dual limit uses the actual physical integrals at all
points. The rows and the operator remain available at the initial clock. -/
def nativeRowQuotientContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {X : Type*} [MetricSpace X] [CompactSpace X] (G : Set X) (j : G → M) : Prop :=
  IsSolutionOn S → Dense G →
    ∀ (α a T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric 𝓘(ℝ, E) W)
      (l : G → W) (A : ℝ → ℝ → ℝ) (K : ℝ → ℝ),
    α < a → a < T → nativeVarianceGeometry S α T → nativeScalarSmoothing S a T A K →
    (∀ z, (l z).val = j z) → nativeTerminalMetricLimit S T W h →
    (∀ x y : G, riemannianEDistOf h (l x) (l y) ≤ edist (x : X) (y : X)) →
    nativeCommonHeatNets S G j T →
    let μ := fun r => riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric r)
    (∀ s ∈ Ioo a T, ∀ᵐ x ∂μ s, x ∈ (W : Set M)) →
    (∀ s ∈ Ioo a T, ∃ c ∈ Ioo s T, nativeOpenLogSlab S W c (c - s)) →
    ∃ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (F : ℝ → G → (M →ᵇ ℝ) → ℝ)
        (k : ∀ r, X → Lp ℝ 2 (μ r)),
      (∀ s ∈ Ico a T, nativeRegularClock S G j s T (k s) ∧
        CanonicalKahlerPotential.IsKahler (S.family.metric s) ∧
        nativeHeatRowFamily (μ s) (Subtype.val : G → X) (K s) (T - s) (F s) (k s) ∧
        (∀ y f, Tendsto (fun t => P s t f (j y)) (𝓝[<] T) (𝓝 (F s y f))) ∧
        ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) ∧
      (∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
        nativeFixedPoleHeat a T ν P ∧
          ∀ r ∈ Ico a T, ν r ≪ μ r ∧ ν r ≤ ENNReal.ofReal (K r) • μ r ∧
            ∀ f : M → ℝ, Integrable f (μ r) →
              Integrable f (ν r) ∧ (∫ x, f x ∂ν r) = nativeRowEval (μ r) (k r) f z) ∧
      let e := fun s => riemannianEDistOf (S.family.metric s)
      let unit := fun s (f : M →ᵇ ℝ) => ∀ u v, edist (f u) (f v) ≤ e s u v
      let H := fun s (f : M →ᵇ ℝ) z => ∫ x, f x ∂nativeRowMeasure (μ s) (k s z)
      let Y := fun s => {g : X → ℝ | ∃ f, unit s f ∧ H s f = g}
      ∃ J : X → C(X, ℝ), let p := Set.rangeFactorization J
        Function.Surjective p ∧ LipschitzWith 1 p ∧ CompactSpace (Set.range J) ∧
        (∀ x y : Set.range J, ∃ γ : ℝ → Set.range J,
          LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y ∧
          ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y),
            dist (γ s) (γ t) = |s - t|) ∧
        (∀ x y, J x y = dist (p x) (p y)) ∧
        (∀ x y : G, Tendsto (fun t => e t (j x) (j y)) (𝓝[<] T) (𝓝 (edist (p x) (p y)))) ∧
        (∀ᶠ s in 𝓝[<] T, ∀ f, unit s f → ∀ x y,
          dist (H s f x) (H s f y) ≤ dist (p x) (p y)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x, ∃ (z : G) (f : M →ᵇ ℝ), unit t f ∧
          (∀ u, f u = (e t (j z) u).toReal) ∧ ∀ y, |H t f y - dist (p x) (p y)| ≤ ε) ∧
        TendstoUniformly (fun t (p : X × X) => nativeHeatGap (Y t) p.1 p.2)
          (fun w => dist (p w.1) (p w.2)) (𝓝[<] T)

local notation "II" => 𝓘(ℝ, E)

/-- The regular concentration bound is applied after the compact trial
has been fixed. The resulting unit evaluations agree on the dense image
and hence everywhere with the continuous physical integrals. -/
theorem native_row_quotient {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X : Type*} [MetricSpace X] [CompactSpace X] (G : Set X) (j : G → M) :
    nativeRowQuotientContract S G j := by
  intro hS hG α a T W h l A K hα ha hg hsm hl hm hi hn μ hW ho
  obtain ⟨b, hb, B, hB, hd⟩ := native_net_diameter S G j a T W h l ha hn hm hl hi
  obtain ⟨P, F, k, hc, hL, hprop, hν⟩ := native_intrinsic_rows S G j hS hG
    α a T W h l A K hα ha hg hsm hl hm hi hW ho
  refine ⟨P, F, k, hc, hν, ?_⟩
  intro e unit H Y
  have hinc : Ioo b T ⊆ Ioo a T := fun _ hs => ⟨hb.1.trans_lt hs.1, hs.2⟩
  have hsub : Ioo b T ⊆ Ico a T := fun _ hs => ⟨(hinc hs).1.le, hs.2⟩
  have htail : ∀ᶠ s in 𝓝[<] T, s ∈ Ioo b T := Ioo_mem_nhdsLT hb.2
  have hK := htail.mono fun r hr => (hc r (hsub hr)).2.1
  have he (s : ℝ) (hs : s ∈ Ioo b T) (f : M →ᵇ ℝ) :
      Continuous (H s f) ∧ ∀ z : G, H s f z = F s z f := by
    have : IsFiniteMeasure (μ s) := (hc s (hsub hs)).1.2.2.2.2.1
    have hk := (hc s (hsub hs)).2.2.1
    have eq : H s f = nativeRowEval (μ s) (k s) f := funext fun z =>
      (native_row_measure (μ s) (Subtype.val : G → X) (K s) (T - s) (F s) (k s)
        hk z).2.2.2.1 f
    rw [eq]
    exact ⟨(hk.2.1 f).1, (hk.2.1 f).2.1⟩
  have hbump (z : G) (f : M →ᵇ ℝ) (hf : HasCompactSupport f)
      (hw : tsupport (f : M → ℝ) ⊆ (W : Set M)) (hs : ContMDiff II 𝓘(ℝ) ∞ f)
      (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (h1 : f (j z) = 1) :
      Tendsto (fun s => F s z f) (𝓝[<] T) (𝓝 1) := by
    let u : C^∞⟮II, M; ℝ⟯ := ⟨f, hs⟩
    obtain ⟨C, c, hC, hct, hΔ⟩ := native_kahler_bumps S T W h hK hm u hf hw
    have ht : Tendsto (fun s => 1 - C * (T - s)) (𝓝[<] T) (𝓝 1) := by
      have hlim : Tendsto (fun s => s) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
      simpa using (((hlim.const_sub T).const_mul C).const_sub 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
    · filter_upwards [htail, Ioo_mem_nhdsLT hct] with s hsb hsc
      obtain ⟨hT, hD, hv, hsl, hμ, A', L, U, hU, hu, hE, h0, F', K', ht', hk⟩ :=
        (hc s (hsub hsb)).1
      have hbound := native_regular_bump S j (Subtype.val : G → X) hS s T hT hD hv
        hsl hμ A' L U hU hu hE h0 F' K' (k s) ht' hk z
      rw [← (he s hsb f).2 z, ← h1]
      exact hbound.2 u hf h01 C hC
        (fun r hr => hΔ r ⟨hsc.1.trans hr.1, hr.2⟩)
    filter_upwards [htail] with s hsb
    obtain ⟨L, hfunc, hval⟩ := hL s (hsub hsb) z
    have hpos := (hfunc.2 (1 - f) (fun x => sub_nonneg.mpr (h01 x).2)).1
    rw [map_sub, hfunc.1, hval] at hpos
    exact sub_nonneg.mp hpos
  have hq := native_terminal_quotient S G j hG b T B W h l (fun s f z => F s z f) P hn
    hb.2 hB hm hl hi hd
  have hl' (s) (hs : s ∈ Ioo b T) (z : G) := hL s (hsub hs) z
  obtain ⟨U, hU, hu, J, hp, hj, hcp, hgeo, hJ, hdist, hdom, hw, hlim⟩ := hq
    (fun s hs z => (hl' s hs z).imp fun _ ht =>
      ⟨ht.1.1, fun f hf => (ht.1.2 f hf).1, ht.2⟩) hbump
    (fun s hs f hf => ⟨fun z => (hc s (hsub hs)).2.2.2.1 z f,
      hprop s (hinc hs) f hf⟩)
  have heq (s) (hs : s ∈ Ioo b T) (f) (hf : unit s f) : U s f = H s f := by
    refine hG.denseRange_val.equalizer (hu s hs f hf).continuous (he s hs f).1 ?_
    exact funext fun z => (hU s f z).trans ((he s hs f).2 z).symm
  refine ⟨J, hp, hj, hcp, hgeo, hJ, hdist, ?_, ?_, ?_⟩
  · filter_upwards [htail] with s hs
    intro f hf
    rw [← heq s hs f hf]
    exact hdom s hs f hf
  · intro ε hε
    filter_upwards [htail, hw ε hε] with s hs hsw
    intro x
    obtain ⟨z, f, hf, hv, hz⟩ := hsw x
    refine ⟨z, f, hf, hv, ?_⟩
    rw [← heq s hs f hf]
    exact hz
  intro V hV
  filter_upwards [htail, hlim V hV] with s hs hv
  have hy : Y s = {g : X → ℝ | ∃ f, unit s f ∧ U s f = g} := by
    ext g
    exact exists_congr fun f => and_congr_right fun hf => by rw [heq s hs f hf]
  rw [hy]
  exact hv

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_row_quotient))

end DifferentialGeometry.PDE.RicciFlow
end
