open import Logic
open import Lifting
open import Lambda
open import Predicates
open import Relations.ClosureOperators
open import Reduction
open import Conversion

module FPC.WeakHeadReductions where 

WHNF : ∀ {X} → Λ X → Set 
WHNF t = ∀ u → ¬ (t ⟶w u)

var⊆WHNF : ∀ {X} {x : X} → var x ∈ WHNF 
var⊆WHNF u (red⟶w ())

abs⊆WHNF : ∀ {X} {r : Λ (↑ X)} → abs r ∈ WHNF 
abs⊆WHNF u (red⟶w ())

appvar⊆WHNF : ∀ {X} {x : X} {t : Λ X} → app (var x) t  ∈ WHNF 
appvar⊆WHNF u (red⟶w ())
appvar⊆WHNF u (appL⟶w (red⟶w ()))

WHNF↓s⊆WHNF : ∀ {X} {s t : Λ X} → s ⟶s t → s ∈ WHNF → t ∈ WHNF 
WHNF↓s⊆WHNF s→t s∈W u (red⟶w (redex e)) with s→t 
... | red⟶s {s = s'} s→s' s'→rdx = s∈W s' s→s'
... | app⟶s (red⟶s {s = s'} w _) _ = s∈W _ (appL⟶w w)
... | app⟶s (abs⟶s c) c₁ = s∈W _ (red⟶w (redex refl))
WHNF↓s⊆WHNF (red⟶s w s→t) s∈W u (appL⟶w t→u) = s∈W _ w
WHNF↓s⊆WHNF (app⟶s s→t s→t₁) s∈W u (appL⟶w t→u) 
  = WHNF↓s⊆WHNF s→t (λ u s1→u → s∈W _ (appL⟶w s1→u)) _ t→u

⟶w-unique-tgt : ∀ {X} {s t1 t2 : Λ X} → s ⟶w t1 → s ⟶w t2 → t1 ≡ t2
⟶w-unique-tgt (red⟶w (redex e1)) (red⟶w (redex e2)) = e1 ~! e2
⟶w-unique-tgt (red⟶w (redex e)) (appL⟶w (red⟶w ()))
⟶w-unique-tgt (appL⟶w (red⟶w ())) (red⟶w (redex e))
⟶w-unique-tgt (appL⟶w {r = r} s→t1) (appL⟶w s→t2)
  = cong (λ z → app z r) (⟶w-unique-tgt s→t1 s→t2)

⟶w⋆-TP : ∀ {X} {s t u : Λ X} → s ⟶w⋆ t → s ⟶w⋆ u → t ⟶w⋆ u ⊔ u ⟶w⋆ t
⟶w⋆-TP ε⋆ s→u = in1 s→u
⟶w⋆-TP s→t@(s→s' ,⋆ s'→t) ε⋆ = in2 s→t
⟶w⋆-TP {u = u} (s→s' ,⋆ s'→t) (s→s'' ,⋆ s''→u) 
  = ⟶w⋆-TP s'→t (transp (λ x → x ⟶w⋆ u) (⟶w-unique-tgt s→s'' s→s') s''→u)

⟶w⋆-WHNF : ∀ {X} {s t u : Λ X} → s ⟶w⋆ t → s ⟶w⋆ u → u ∈ WHNF → t ⟶w⋆ u 
⟶w⋆-WHNF s→t s→u u∈W with ⟶w⋆-TP s→t s→u 
... | in1 t→u = t→u
... | in2 ε⋆ = ε⋆
... | in2 (u→u' ,⋆ u'→t) = ∅ (u∈W _ u→u')

open import ARS.Properties
open import ARS.Implications
open Hierarchy-Implications

⟶w-CR : ∀ {X} → _⟶w_ {X} isCR
⟶w-CR s s→t s→u with ⟶w⋆-TP s→t s→u
... | in1 b→c = _ ,, b→c , ε⋆
... | in2 c→b = _ ,, ε⋆ , c→b

WHNF⟶w⋆≡ : ∀ {X} {s t : Λ X} → (s ⟶w⋆ t) → s ∈ WHNF → s ≡ t 
WHNF⟶w⋆≡ ε⋆ s∈WHNF = refl
WHNF⟶w⋆≡ (W ,⋆ s→t) s∈WHNF = ∅ (s∈WHNF _ W)

WHNF-unique : ∀ {X} {s t1 t2 : Λ X} → s ⟶w⋆ t1 → s ⟶w⋆ t2 → t1 ∈ WHNF → t2 ∈ WHNF → t1 ≡ t2 
WHNF-unique {X} {s} {t1} {t2} s→t1 s→t2 t1∈W t2∈W
  with NP→UN {R = _⟶w_ {X}} (MP→NP (CR→MP (⟶w-CR _)))
... | un = un {t1} {t2} (t1∈W _) (t2∈W _) s→t1 s→t2

⟶s\⟶w : ∀ {X} {s t1 t2 : Λ X} → s ⟶s t1 → s ⟶w t2 → Σ[ u ∈ Λ X ] ((_⟶w_ ʳ) t1 u × t2 ⟶s u)
⟶s\⟶w var⟶s (red⟶w ())
⟶s\⟶w (abs⟶s s→t1) (red⟶w ())
⟶s\⟶w (red⟶s {t = t1} W s→t1) s→t2 rewrite ⟶w-unique-tgt s→t2 W = t1 ,, εʳ , s→t1
⟶s\⟶w (app⟶s {s2 = s2} {t1} {t2} (red⟶s (red⟶w ()) s→t1) s→t3) (red⟶w (redex {r} {s} e))
⟶s\⟶w (app⟶s {s2 = .(abs _)} {t1} {t2} (abs⟶s {r2 = r2} s→t1) s→t3) (red⟶w (redex {r} {s} e))
  = r2 [ t2 ]ₒ ,, axʳ (red⟶w (redex refl) ) , transp _ e (⟶s[⟶s]ₒ s→t1 s→t3)
⟶s\⟶w (app⟶s {t2 = t2} s→t1 s→t3) (appL⟶w s→t2) with ⟶s\⟶w s→t1 s→t2
... | u ,, axʳ s2→u , t→u = app u t2 ,, axʳ (appL⟶w s2→u ) , app⟶s t→u s→t3
... | u ,, εʳ , t→u = app u t2 ,, εʳ , (app⟶s t→u s→t3)

⟶s\⟶w⋆ : ∀ {X} {s t1 t2 : Λ X} → s ⟶s t1 → s ⟶w⋆ t2 → Σ[ u ∈ Λ X ] (t1 ⟶w⋆ u × t2 ⟶s u)
⟶s\⟶w⋆ {s = s} s→t1 ε⋆ = _ ,, ε⋆ , s→t1
⟶s\⟶w⋆ {s = s} s→t1 (s→y ,⋆ y→t2) 
  with ⟶s\⟶w s→t1 s→y 
... | v ,, εʳ , y→v = ⟶s\⟶w⋆ y→v y→t2
... | v ,, axʳ t1→v , y→v 
  with ⟶s\⟶w⋆ y→v y→t2
... | u ,, v→u , t2→u = u ,, (t1→v ,⋆ v→u) , t2→u

⟶ps\⟶w⋆ : ∀ {X} {s t1 t2 : Λ X} → s ⟶ps t1 → s ⟶w⋆ t2 → Σ[ u ∈ Λ X ] (t1 ⟶w⋆ u × t2 ⟶ps u)
⟶ps\⟶w⋆ s→t1 s→t2 
  with ⟶s\⟶w⋆ (⟶ps⊆⟶s s→t1) s→t2
... | (u ,, t1→u , t2→u) = u ,, t1→u , ⟶s⊆⟶ps t2→u

⟶s-WHNF : ∀ {X} {s t : Λ X} → s ⟶s t → t ∈ WHNF → Σ[ w ∈ Λ X ] (s ⟶w⋆ w × (w ∈ WHNF × w ⟶s t))
⟶s-WHNF (red⟶s s→s' s'→t) t∈W 
  with ⟶s-WHNF s'→t t∈W 
... | (w ,, s'→w , (w∈W , w→t)) = w ,, (s→s' ,⋆ s'→w) , (w∈W , w→t)
⟶s-WHNF (var⟶s {x}) t∈W = var x ,, ε⋆ , (var⊆WHNF , var⟶s)
⟶s-WHNF (abs⟶s {r1} {r2} s→t) t∈W = abs r1 ,, ε⋆ , (abs⊆WHNF , abs⟶s s→t)
⟶s-WHNF (app⟶s {s1} {s2} {t1} {t2} s1→s2 t1→t2) t∈W
  with ⟶s-WHNF s1→s2 (λ u s2→u → t∈W _ (appL⟶w s2→u))
... | (w ,, s1→w , (w∈W , w→s2)) = app w t1 ,, appL⟶w⋆ s1→w , (wt1∈W , app⟶s w→s2 t1→t2)
  where red→WHNF : ∀ {y} → abs y ⟶s s2 → ⊥ 
        red→WHNF (red⟶s (red⟶w ()) R)
        red→WHNF (abs⟶s R) = t∈W _ (red⟶w (redex refl))
        wt1∈W : app w t1 ∈ WHNF
        wt1∈W u (appL⟶w wt1→u) = w∈W _ wt1→u
        wt1∈W u (red⟶w (redex refl)) = red→WHNF w→s2


