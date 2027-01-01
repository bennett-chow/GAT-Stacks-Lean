import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.MorseCoordinates
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.RetainedMap

/-! A marked scalar comparison of body charts induces a genuine compact sublevel diffeomorphism. -/
noncomputable section
open Set Metric Filter Function Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Topology.Morse
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
local notation:max "Half" n:arg => morseModelWithCornersHalfSpace n

/-- A regular cut of a fourfold with its canonical manifold-with-boundary smooth structure. -/
def EquivalentFourBodyCuts {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Euc 4) M] [ChartedSpace (Euc 4) N]
    [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ N] (f : M → ℝ) (g : N → ℝ)
    (hf : ContMDiff (bodyMorseCoordinates 4) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (bodyMorseCoordinates 4) 𝓘(ℝ, ℝ) ∞ g)
    (hrf : ∀ x, f x = 0 → ¬ IsCriticalPointAt (bodyMorseCoordinates 4) f x)
    (hrg : ∀ x, g x = 0 → ¬ IsCriticalPointAt (bodyMorseCoordinates 4) g x) : Prop :=
  letI := manifoldSublevelChartedSpace (bodyMorseCoordinates 4) f 0 hf hrf
  letI := manifoldSublevelChartedSpace (bodyMorseCoordinates 4) g 0 hg hrg
  ∃ e : (SublevelSpace f 0) ≃ₘ⟮Half 3, Half 3⟯ (SublevelSpace g 0),
    ∀ z, g (e z).val = 0 ↔ f z.val = 0

/-- Native source chart slopes, a uniform error in the transported first jet, and compact
capture of the regular band suffice for equivalence of the two original smooth cuts. -/
theorem equivalent_four_body_cuts_of_chart_comparison {M N J : Type} [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace (Euc 4) M] [ChartedSpace (Euc 4) N]
    [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ N] [T2Space M]
    (U : Opens M) [SigmaCompactSpace U] (V : Opens N) (e : U ≃ₘ⟮𝓡 4, 𝓡 4⟯ V)
    (T : M → N) (hT : ∀ x : U, (e x).val = T x.val) (φ : J → Euc 4 → M)
    {u : ℝ} (hcover : (U : Set M) ⊆ ⋃ a, φ a '' ball 0 u)
    (hsmooth : ∀ a, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (φ a) (ball 0 u)) (f : M → ℝ) (g : N → ℝ)
    (hf : ContMDiff (bodyMorseCoordinates 4) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (bodyMorseCoordinates 4) 𝓘(ℝ, ℝ) ∞ g)
    (hrf : ∀ x, f x = 0 → ¬ IsCriticalPointAt (bodyMorseCoordinates 4) f x)
    (hrg : ∀ x, g x = 0 → ¬ IsCriticalPointAt (bodyMorseCoordinates 4) g x)
    {η d : ℝ} (hη : 0 < η) (hd : 0 < d) (hband : IsCompact {x | |f x| ≤ 3 * η})
    (hin : ∀ x, f x ≤ 3 * η → x ∈ U) (hin' : ∀ y, g y ≤ 0 → y ∈ V)
    (hval : ∀ a z, z ∈ ball 0 u → |g (T (φ a z)) - f (φ a z)| ≤ η)
    (hjet : ∀ a z, z ∈ ball 0 u → ‖fderiv ℝ (g ∘ T ∘ φ a) z - fderiv ℝ (f ∘ φ a) z‖ ≤ d / 2)
    (htr : ∀ a z, z ∈ ball 0 u → |f (φ a z)| ≤ 3 * η →
      ∃ w : Euc 4, ‖w‖ ≤ 1 ∧ d ≤ fderiv ℝ (f ∘ φ a) z w) :
    EquivalentFourBodyCuts f g hf hg hrf hrg := by
  let I := bodyMorseCoordinates 4
  let e' := bodyMorseDiffeomorph e
  let f₀ (x : U) := f x.val
  let f₁ (x : U) := g (e' x).val
  have hf₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀ := hf.comp contMDiff_subtype_val
  have hf₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁ := hg.comp (contMDiff_subtype_val.comp e'.contMDiff)
  have hc : IsCompact {x : U | |f₀ x| ≤ 3 * η} := by
    apply Subtype.isCompact_iff.mpr
    convert hband using 1
    ext x
    exact ⟨fun ⟨y,hy,he⟩ => he ▸ hy,fun hx => ⟨⟨x,hin x ((le_abs_self _).trans hx)⟩,hx,rfl⟩⟩
  have hclose (x : U) : |f₁ x - f₀ x| ≤ η := by
    obtain ⟨a,z,hz,he⟩ := mem_iUnion.mp (hcover x.property)
    change |g (e x).val - f x.val| ≤ η
    rw [hT,← he]
    exact hval a z hz
  have hboth (x : U) (hx : |f₀ x| ≤ 3 * η) : ∃ w : TangentSpace I x,
      (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) f₀ x w ∧ (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) f₁ x w := by
    obtain ⟨a,z,hz,he⟩ := mem_iUnion.mp (hcover x.property)
    obtain ⟨q,hq,hqs,hqe⟩ := exists_parameter_lift_into_open U (he.symm ▸ x.property)
      ((hsmooth a).contMDiffAt (isOpen_ball.mem_nhds hz))
    have hqx : q z = x := Subtype.ext (hq.trans he)
    have hf₀q : f₀ ∘ q =ᶠ[𝓝 z] f ∘ φ a := hqe.mono fun _ h => congrArg f h
    have hf₁q : f₁ ∘ q =ᶠ[𝓝 z] g ∘ T ∘ φ a := hqe.mono fun y h =>
      congrArg g ((hT (q y)).trans (congrArg T h))
    obtain ⟨w,hw,hpos⟩ := htr a z hz (he.symm ▸ hx)
    let A := fderiv ℝ (g ∘ T ∘ φ a) z - fderiv ℝ (f ∘ φ a) z
    have hA := (A.le_opNorm w).trans (mul_le_mul (hjet a z hz) hw (norm_nonneg _) (by positivity))
    have hs : 0 < fderiv ℝ (g ∘ T ∘ φ a) z w := by
      change |fderiv ℝ (g ∘ T ∘ φ a) z w - fderiv ℝ (f ∘ φ a) z w| ≤ d / 2 * 1 at hA
      linarith [(abs_le.mp hA).1]
    rw [← hqx]
    apply exists_positive_mfderiv_of_chart_direction hqs hf₀.contMDiffAt hf₁.contMDiffAt
    · rw [hf₀q.fderiv_eq]
      exact hd.trans_le hpos
    · rw [hf₁q.fderiv_eq]
      exact hs
  have hrel := relativeSublevelDiffeomorph_of_close I hf₀ hf₁ hη hclose hc hboth
    isClosed_empty (fun _ h => h.elim)
  obtain ⟨d,_,hd'⟩ := exists_sublevel_diffeomorph_of_open_comparison U V e' hf hg hrf hrg
    (fun x hx => hin x (by linarith)) hin' ∅ hrel
  exact ⟨d,hd'⟩

end DifferentialGeometry.FourManifold
