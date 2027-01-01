import IndexTheory.Analysis.ModeSeriesSmooth
import IndexTheory.Geometry.CollarModeForm

/-!
# Mode series on the product collar `Y × ℝ`

The collar mode form `modeForm f ξ = w + τ w`, `w = (f ξ₀, f ξ₁, f ξ₂, -f ξ₃, 0)` (lifted),
is the special case `W_j = timeScale f (lift ξ_j)` of `plusOfTuple W = w + τ w`,
`w = (W₀, W₁, W₂, -W₃, 0)`. For any 4-tuple of collar forms with vanishing normal parts the
tangential slices of `plusOfTuple W` are those of `W` (`slices_plusOfTuple`).

`modeSeriesPlus` is `plusOfTuple` of the mode series `Wⱼ = Σᵢ aᵢ(u) ξᵢ,ⱼ` of a family of
4-tuples `ξᵢ` (`modeSeriesForm`): an element of `Ω⁺` whose slices are `Σᵢ aᵢ(s) ξᵢ`
(`hasSum_slices_modeSeriesPlus`, the series form of `SlicesMode`).
-/

noncomputable section

open Bundle Manifold DifferentialGeometry Set
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)

/-- `w + τ w` for `w = (W₀, W₁, W₂, -W₃, 0)`. -/
def plusOfTuple (W : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 :=
  (W.1, W.2.1, W.2.2.1, -W.2.2.2, 0) +
    (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).tau
      (W.1, W.2.1, W.2.2.1, -W.2.2.2, 0)

theorem modeForm_eq_plusOfTuple (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) :
    modeForm h o f hf ξ = plusOfTuple h o (timeScale f hf (lift ξ.1),
      timeScale f hf (lift ξ.2.1), timeScale f hf (lift ξ.2.2.1), timeScale f hf (lift ξ.2.2.2)) :=
  rfl

theorem plusOfTuple_mem_plus (W : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) :
    plusOfTuple h o W ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus := by
  rw [StarComplex4.Data.mem_plus, plusOfTuple, map_add, StarComplex4.Data.tau_tau, add_comm]

omit [T2Space Y] in
private theorem msc_slice_zero (t : ℝ) {k : ℕ} :
    slice t (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) = 0 := by
  have hz := slice_smul t 0 (0 : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
  rwa [zero_smul, zero_smul] at hz

/-- **Slices of `w + τ w`.** If `W₁, W₂, W₃` have no normal part, the tangential slices of
`plusOfTuple W` are `(W₀, W₁, W₂, W₃)|_s`. -/
theorem slices_plusOfTuple (W : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3)
    (h₁ : normal W.2.1 = 0) (h₂ : normal W.2.2.1 = 0) (h₃ : normal W.2.2.2 = 0) (s : ℝ) :
    slice s (plusOfTuple h o W).1 = slice s W.1 ∧
      slice s (plusOfTuple h o W).2.1 = slice s W.2.1 ∧
      slice s (plusOfTuple h o W).2.2.1 = slice s W.2.2.1 ∧
      -slice s (plusOfTuple h o W).2.2.2.1 = slice s W.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show slice s (W.1 +
      -metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h o) 0) = slice s W.1
    rw [map_zero, neg_zero, add_zero]
  · show slice s (W.2.1 +
      metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h o) (-W.2.2.2)) =
        slice s W.2.1
    rw [slice_add, slice_hodgeStarThreeForm_product, normal_neg, h₃, neg_zero, msc_slice_zero,
      map_zero, add_zero]
  · show slice s (W.2.2.1 +
      metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o) W.2.2.1) =
        slice s W.2.2.1
    rw [slice_add, slice_hodgeStarTwoForm_product, h₂, msc_slice_zero, map_zero, add_zero]
  · show -slice s (-W.2.2.2 +
      -metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o) W.2.1) =
        slice s W.2.2.2
    rw [slice_add, slice_neg, slice_neg, slice_hodgeStarOneForm_product, h₁, msc_slice_zero,
      map_zero, neg_zero, add_zero, neg_neg]

/-! ### The mode-series element of `Ω⁺` -/

section Series

open ModeSeries

variable [CompactSpace Y] {ι : Type*}

instance instNeZeroFinrankEuclid3 : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
  ⟨by simp⟩

/-- Smooth, rapid mode data for 4-tuples `ξᵢ` of forms on `Y`: each component family has
polynomial jet bounds in the weights `wᵢ`, and the coefficients `aᵢ` are smooth on `ℝ` and rapid. -/
structure ModeData (ξ : ι → DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3) (w : ι → ℝ)
    (a : ι → ℝ → ℝ) : Prop where
  jet₀ : JetPolyBounded h (fun i => (ξ i).1) w
  jet₁ : JetPolyBounded h (fun i => (ξ i).2.1) w
  jet₂ : JetPolyBounded h (fun i => (ξ i).2.2.1) w
  jet₃ : JetPolyBounded h (fun i => (ξ i).2.2.2) w
  smooth : ∀ i, ContDiff ℝ ∞ (a i)
  rapid : CoeffRapid a w univ

/-- The four component mode series `Wⱼ = Σᵢ aᵢ(u) ξᵢ,ⱼ`. -/
def modeSeriesTuple {ξ : ι → DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3} {w : ι → ℝ} {a : ι → ℝ → ℝ}
    (hd : ModeData h ξ w a) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 :=
  (modeSeriesForm h _ w hd.jet₀ a hd.smooth hd.rapid,
    modeSeriesForm h _ w hd.jet₁ a hd.smooth hd.rapid,
    modeSeriesForm h _ w hd.jet₂ a hd.smooth hd.rapid,
    modeSeriesForm h _ w hd.jet₃ a hd.smooth hd.rapid)

/-- **The collar mode series** `Σᵢ modeForm aᵢ ξᵢ ∈ Ω⁺`. -/
def modeSeriesPlus {ξ : ι → DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3} {w : ι → ℝ} {a : ι → ℝ → ℝ}
    (hd : ModeData h ξ w a) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 :=
  plusOfTuple h o (modeSeriesTuple h hd)

theorem modeSeriesPlus_mem_plus {ξ : ι → DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3} {w : ι → ℝ} {a : ι → ℝ → ℝ}
    (hd : ModeData h ξ w a) :
    modeSeriesPlus h o hd ∈
      (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus :=
  plusOfTuple_mem_plus h o _

/-- **Slices of the collar mode series** (series form of `SlicesMode`): at every time `s` and
point `y`, the tangential slices `(a₀, a₁, a₂, -a₃)` are `Σᵢ aᵢ(s) ξᵢ(y)`. -/
theorem hasSum_slices_modeSeriesPlus
    {ξ : ι → DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3} {w : ι → ℝ} {a : ι → ℝ → ℝ}
    (hd : ModeData h ξ w a) (s : ℝ) (y : Y) :
    HasSum (fun i => a i s • (ξ i).1 y) (slice s (modeSeriesPlus h o hd).1 y) ∧
      HasSum (fun i => a i s • (ξ i).2.1 y) (slice s (modeSeriesPlus h o hd).2.1 y) ∧
      HasSum (fun i => a i s • (ξ i).2.2.1 y) (slice s (modeSeriesPlus h o hd).2.2.1 y) ∧
      HasSum (fun i => a i s • (ξ i).2.2.2 y) ((-slice s (modeSeriesPlus h o hd).2.2.2.1) y) := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := slices_plusOfTuple h o (modeSeriesTuple h hd)
    (normal_modeSeriesForm h _ w hd.jet₁ a hd.smooth hd.rapid)
    (normal_modeSeriesForm h _ w hd.jet₂ a hd.smooth hd.rapid)
    (normal_modeSeriesForm h _ w hd.jet₃ a hd.smooth hd.rapid) s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [modeSeriesPlus, e₀]
    exact hasSum_slice_modeSeriesForm h _ w hd.jet₀ a hd.smooth hd.rapid s y
  · rw [modeSeriesPlus, e₁]
    exact hasSum_slice_modeSeriesForm h _ w hd.jet₁ a hd.smooth hd.rapid s y
  · rw [modeSeriesPlus, e₂]
    exact hasSum_slice_modeSeriesForm h _ w hd.jet₂ a hd.smooth hd.rapid s y
  · rw [modeSeriesPlus, e₃]
    exact hasSum_slice_modeSeriesForm h _ w hd.jet₃ a hd.smooth hd.rapid s y

end Series

end Collar

end IndexTheory

end
