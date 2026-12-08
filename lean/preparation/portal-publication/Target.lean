import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.Span

/-- The vector space with basis the nonzero elements of the semigroup. -/
abbrev BergmanQ19Q15Contracted (F S : Type*) [Zero F] [Zero S] :=
  {s : S // s ≠ 0} →₀ F

/-- The absorbing zero of the semigroup is represented by the zero vector. -/
noncomputable def bergmanQ19Q15Delta (F S : Type*) [Field F] [Zero S] (s : S) :
    BergmanQ19Q15Contracted F S := by
  classical
  exact if h : s = 0 then 0 else Finsupp.single ⟨s, h⟩ 1

/-- Extend the ordered products of basis elements bilinearly. -/
noncomputable def bergmanQ19Q15Product (F S : Type*) [Field F] [Zero S] [Mul S] :
    BergmanQ19Q15Contracted F S →ₗ[F]
      BergmanQ19Q15Contracted F S →ₗ[F] BergmanQ19Q15Contracted F S :=
  Finsupp.llift (S := F) (R := F) (X := {s : S // s ≠ 0})
    (M := BergmanQ19Q15Contracted F S →ₗ[F] BergmanQ19Q15Contracted F S) (fun s =>
      Finsupp.llift (S := F) (R := F) (X := {s : S // s ≠ 0})
        (M := BergmanQ19Q15Contracted F S) (fun t =>
          bergmanQ19Q15Delta F S (s.val * t.val)))

/-- Index `k` denotes the positive power with exponent `k + 1`. -/
def bergmanQ19Q15PositivePower {A : Type*} [Mul A] (a : A) : ℕ → A
  | 0 => a
  | k + 1 => bergmanQ19Q15PositivePower a k * a

/-- The affirmative proposition for the Question 15 branch of Bergman's Question 19. -/
def wishpool_target_prop : Prop :=
  ∀ (S : Type) [SemigroupWithZero S] (F : Type) [Field F] [CharZero F]
    (X : Set S), X.Finite →
    ∀ k : ℕ,
      Set.InjOn (fun s => bergmanQ19Q15PositivePower s k) X →
      (∀ s ∈ X, s ≠ 0 → bergmanQ19Q15PositivePower s k ≠ 0) →
      letI : Mul (BergmanQ19Q15Contracted F S) := ⟨fun f g => bergmanQ19Q15Product F S f g⟩
      ∀ w ∈ Submodule.span F (bergmanQ19Q15Delta F S '' X),
        w ≠ 0 → bergmanQ19Q15PositivePower w k ≠ 0
