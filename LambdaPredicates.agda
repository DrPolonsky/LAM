open import Logic
open import Lifting
open import Lambda
open import Predicates

{-
The following is defined in Lambda.agda

-- The type of binary relations on lambda terms
ΛRel : Set₁
ΛRel = ∀ {X : Set} → Λ X → Λ X → Set

-}
module LambdaPredicates where

Λ𝓟 : Set₁
Λ𝓟 = ∀ {X} → 𝓟 (Λ X)

Λ𝓡 : Set₁
Λ𝓡 = ΛRel

Functorial : Λ𝓡 → Set₁
Functorial R = ∀ {X Y : Set} (f : X → Y)
                 → ∀ {s t : Λ X} → R s t → R (Λ→ f s) (Λ→ f t)

Substitutive : Λ𝓡 → Set₁
Substitutive R = ∀ {X Y : Set} (f : X → Λ Y) (g : X → Λ Y)
                   → (∀ x → R (f x) (g x)) → ∀ s → R (s [ f ]) (s [ g ])

record ΛCongruence (R : Λ𝓡) : Set₁ where
  constructor ΛCong
  field
    var𝓡 : ∀ {X} (x : X) → R (var x) (var x)
    abs𝓡 : ∀ {X} (r1 r2 : Λ (↑ X)) → R r1 r2 → R (abs r1) (abs r2)
    app𝓡 : ∀ {X} (s1 s2 t1 t2 : Λ X) → R s1 s2 → R t1 t2 → R (app s1 t1) (app s2 t2)

  CongSubst : Functorial R → Substitutive R
  CongSubst Rmap f g fRg (var x) = fRg x
  CongSubst Rmap f g fRg (app s t) =
    app𝓡 (s [ f ]) (s [ g ]) (t [ f ]) (t [ g ])
          (CongSubst Rmap f g fRg s) (CongSubst Rmap f g fRg t)
  CongSubst Rmap f g fRg (abs s) =
    abs𝓡 (s [ lift f ]) (s [ lift g ])
          (CongSubst Rmap (lift f) (lift g) (io𝓟 _ (λ x → Rmap i (fRg x)) (var𝓡 o) ) s )

data Λ^𝓡 (R : Λ𝓡) {X : Set} : Λ X → Λ X → Set where 
  var𝓡 : ∀ {x : X} → Λ^𝓡 R (var x) (var x) 
  app𝓡 : ∀ {s1 s2 t1 t2 : Λ X} → R s1 s2 → R t1 t2 → Λ^𝓡 R (app s1 t1) (app s2 t2)
  abs𝓡 : ∀ {r1 r2 : Λ (↑ X)} → R r1 r2 → Λ^𝓡 R (abs r1) (abs r2) 
