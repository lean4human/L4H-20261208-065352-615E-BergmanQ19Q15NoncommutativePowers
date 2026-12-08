-- trureturing-ref: 6a75e45ffa17e072af804ba14016546336421869
import Target
import D5.S0.Certificates.Algebra.BergmanNoncommutativeSemigroup

open D5.S0.Certificates.Algebra.BergmanNoncommutativeSemigroup
open D5.S0.Certificates.Algebra.BergmanQuestion15Refutation (delta positivePower)

private theorem bergmanQ19Q15PositivePower_eq {A : Type*} [Mul A] (a : A) (k : ℕ) :
    bergmanQ19Q15PositivePower a k = positivePower a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bergmanQ19Q15PositivePower, positivePower, ih]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro affirm
  obtain ⟨_, _, falsePower, truePower, powersNe, differenceNe, differenceInSpan, _, powerZero, _⟩ :=
    right_zero_family ℚ 2 (by decide)
  let gen : Bool → RightZero 2 := generator 2 (by decide)
  have powersInjective : Function.Injective (fun b => positivePower (gen b) 1) := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact False.elim (powersNe hab)
    · exact False.elim (powersNe hab.symm)
    · rfl
  have injOn : Set.InjOn (fun s => positivePower s 1) (Set.range gen) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    exact congrArg gen (powersInjective h)
  have nonzeroOn : ∀ s ∈ Set.range gen, s ≠ 0 → positivePower s 1 ≠ 0 := by
    rintro _ ⟨b, rfl⟩ _
    cases b
    · exact falsePower
    · exact truePower
  have imageEq : delta ℚ (RightZero 2) '' Set.range gen =
      Set.range (fun b => delta ℚ (RightZero 2) (gen b)) := by
    ext v
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨gen b, ⟨b, rfl⟩, rfl⟩
  have inSpan : difference ℚ 2 (by decide) ∈
      Submodule.span ℚ (delta ℚ (RightZero 2) '' Set.range gen) := by
    rw [imageEq]
    exact differenceInSpan
  have h := affirm (RightZero 2) ℚ (Set.range gen) (Set.finite_range gen) 1
  have delta_eq : bergmanQ19Q15Delta ℚ (RightZero 2) = delta ℚ (RightZero 2) := rfl
  simp only [bergmanQ19Q15PositivePower_eq, delta_eq] at h
  exact h injOn nonzeroOn _ inSpan differenceNe powerZero
