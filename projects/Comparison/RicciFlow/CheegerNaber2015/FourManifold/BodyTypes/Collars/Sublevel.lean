import DifferentialGeometry.Topology.Morse.RegularLevel.Isotopy

/-! Stability of regular smooth bodies with a prescribed protected subset. -/
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Topology.Morse
variable {m : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Smooth mutual inverses on the closed sublevels, induced by ambient smooth maps,
carrying the marked boundary to the marked boundary and fixing the protected region. -/
def HasRelativeSublevelDiffeomorph (D : Set M) (f g : M → ℝ) : Prop :=
  ∃ Φ Ψ : M → M, ContMDiff I I ∞ Φ ∧ ContMDiff I I ∞ Ψ ∧
    (∀ x ∈ D, Φ x = x ∧ Ψ x = x) ∧
    (∀ x, f x ≤ 0 → g (Φ x) ≤ 0 ∧ Ψ (Φ x) = x) ∧
    (∀ x, g x ≤ 0 → f (Ψ x) ≤ 0 ∧ Φ (Ψ x) = x) ∧
    (∀ x, f x = 0 → g (Φ x) = 0) ∧ (∀ x, g x = 0 → f (Ψ x) = 0)

/-- The source collar only needs a common positive transverse derivative for the two
functions on a compact band. No second-derivative threshold enters the conclusion. -/
theorem relativeSublevelDiffeomorph_of_close
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {a : ℝ} (ha : 0 < a) (hval : ∀ x, |g x - f x| ≤ a)
    (hK : IsCompact {x | |f x| ≤ 3 * a})
    (hjet : ∀ x, |f x| ≤ 3 * a → ∃ w : TangentSpace I x,
      (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) f x w ∧ (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) g x w)
    {D : Set M} (hD : IsClosed D) (hsep : ∀ x ∈ D, 3 * a < |f x|) :
    HasRelativeSublevelDiffeomorph I D f g := by
  let F (x : M) (t : ℝ) := (1-t)*f x + t*g x
  have hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : M × ℝ => F q.1 q.2) :=
    ((contMDiff_const.sub contMDiff_snd).mul (hf.comp contMDiff_fst)).add
      (contMDiff_snd.mul (hg.comp contMDiff_fst))
  have hdiff (x : M) {t : ℝ} (ht : t ∈ Icc 0 1) : |F x t-f x| ≤ a := by
    have he : F x t-f x = t*(g x - f x) := by dsimp [F]; ring
    rw [he,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (hval x) ht.1).trans (by nlinarith [ht.2])
  have hband (q : M × ℝ) (hv : |F q.1 q.2| ≤ 2*a) (ht : q.2 ∈ Icc 0 1) :
      |f q.1| ≤ 3 * a := by
    have h := abs_sub_le (f q.1) (F q.1 q.2) 0
    rw [sub_zero,sub_zero,abs_sub_comm (f q.1)] at h
    linarith [hdiff q.1 ht]
  have hc : IsClosed {q : M × ℝ | |F q.1 q.2| ≤ 2*a ∧ q.2 ∈ Icc 0 1} :=
    (isClosed_le hF.continuous.abs continuous_const).inter (isClosed_Icc.preimage continuous_snd)
  have hstrip : IsCompact {q : M × ℝ | |F q.1 q.2| ≤ 2*a ∧ q.2 ∈ Icc 0 1} :=
    (hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset hc
      (fun q hq => ⟨hband q hq.1 hq.2,hq.2⟩)
  have hreg (q : M × ℝ) (hv : |F q.1 q.2| ≤ 2*a) (ht : q.2 ∈ Icc 0 1) :
      ¬ IsCriticalPointAt I (fun x => F x q.2) q.1 := by
    obtain ⟨w,hw,hw'⟩ := hjet q.1 (hband q hv ht)
    intro he
    change mfderiv I 𝓘(ℝ, ℝ) (fun x => F x q.2) q.1 = 0 at he
    have hd := (((hf.mdifferentiableAt (by simp) (x := q.1)).hasMFDerivAt.const_smul (1-q.2)).add
      ((hg.mdifferentiableAt (by simp) (x := q.1)).hasMFDerivAt.const_smul q.2)).mfderiv
    change mfderiv I 𝓘(ℝ, ℝ) (fun x => F x q.2) q.1 = _ at hd
    have hwz := congrArg (fun A : TangentSpace I q.1 →L[ℝ] ℝ => A w) (hd.symm.trans he)
    let d₁ : ℝ := mfderiv I 𝓘(ℝ, ℝ) f q.1 w
    let d₂ : ℝ := mfderiv I 𝓘(ℝ, ℝ) g q.1 w
    change (1-q.2)*d₁ + q.2*d₂ = 0 at hwz
    change 0 < d₁ at hw
    change 0 < d₂ at hw'
    rcases lt_or_ge q.2 1 with hlt | hge
    · linarith [mul_pos (sub_pos.mpr hlt) hw,mul_nonneg ht.1 hw'.le]
    · have ht' : q.2 = 1 := le_antisymm ht.2 hge
      rw [ht',sub_self,zero_mul,one_mul,zero_add] at hwz
      exact hw'.ne' hwz
  have hs (x : M) (hx : x ∈ D) (t : ℝ) (ht : t ∈ Icc 0 1) : 2*a < |F x t| :=
    lt_of_not_ge (fun hn => (hsep x hx).not_ge (hband (x,t) hn ht))
  have hsign (x : M) (hx : x ∈ D) : F x 0 ≤ 0 ↔ F x 1 ≤ 0 := by
    simp only [F,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add]
    have hh := hsep x hx
    have hv := abs_le.mp (hval x)
    rcases lt_or_ge (f x) 0 with hn | hp
    · rw [abs_of_neg hn] at hh
      exact ⟨fun _ => by linarith [hv.2],fun _ => hn.le⟩
    · rw [abs_of_nonneg hp] at hh
      exact ⟨fun h => by linarith,fun h => by linarith [hv.1]⟩
  obtain ⟨Φ,Ψ,hΦ,hΨ,hfix,hfwd,hback,hbnd,hbnd',_,_,hleft,hright⟩ :=
    exists_relDiffeomorph_sublevel_of_regularFamily I F hF a ha hstrip hreg D hD hs hsign
  simp only [F,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add] at *
  exact ⟨Φ,Ψ,hΦ,hΨ,hfix,fun x hx => ⟨hfwd x hx,hleft x hx⟩,
    fun y hy => ⟨hback y hy,hright y hy⟩,hbnd,hbnd'⟩

end DifferentialGeometry.FourManifold
