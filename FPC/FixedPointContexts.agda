open import Logic
open import Lifting
open import Lambda
open import Predicates
open import Relations.ClosureOperators
open import Reduction
open import Conversion
open import FPC.WeakHeadReductions

open WeakInternalReduction 


module FPC.FixedPointContexts where

-- The Owl Combinator δ = λyx.x(yx)
SI : ∀ {X} → Λ X
SI = abs (abs (app (var o) (app (var (i o)) (var o) ) ) )

SI⟶w : ∀ {X} {t : Λ X} → app (Λ→i (app SI t)) (var o) ⟶w⋆ app (var o) (app (Λ→i t) (var o))
SI⟶w = appL⟶w (red⟶w (redex refl)) ,⋆ (red⟶w (redex e) ,⋆ ε⋆)
  where e = cong2 app refl (cong2 app (bind-lift2 (var o) _) refl)

SI∈NF : ∀ {X} → SI {X} ∈ NF 
SI∈NF N (abs⟶β (abs⟶β (appL⟶β (red⟶β ()))))
SI∈NF N (abs⟶β (abs⟶β (appR⟶β (appL⟶β (red⟶β ())))))
SI∈NF N (abs⟶β (abs⟶β (appR⟶β (appR⟶β (red⟶β ())))))

appSI : ∀ {X} {Y Z} {Y1 : Λ (↑ X)} → app Y SI ⟶s Z → Y ⟶w⋆ abs Y1 → 
              Σ[ Z1 ∈ Λ X ] (Z ⟶w⋆ Z1 × (Y1 [ SI ]ₒ ⟶s Z1))
appSI Yδ→Z Y→λY1 = ⟶s\⟶w⋆ Yδ→Z (appL⟶w⋆ Y→λY1 ⋆!⋆ (red⟶w (redex refl) ,⋆ ε⋆) ) 

-- appSIx : ∀ {X} {Y Y0 Z0} {Y1 Z1 : Λ (↑ X)} →
--                app Y SI ⟶s Z0 → Y ⟶w⋆ abs Y0 → Y1 ⟶w⋆ app (var o) Y1
--                Σ[ Z1 ∈ Λ X ] (app (Λ→i Z) (var o) ⟶w⋆ Z1 × (app Y1 [ SI ]ₒ ⟶s Z1))


-- A fixed point combinator is a fixed point of SI 
FPC : ∀ {X} → 𝓟 (Λ X) 
FPC t = t =β app SI t 

-- A fixed point context is a term t ∈ Λ(X,vₒ) s.t. t =β vₒt
FPCx : ∀ {X} → 𝓟 (Λ (↑ X))
FPCx t = t =β app (var o) t

-- Alternatively, it is aterm t s.t. t ⟶β⋆ u and t ⟶β⋆ xu for some u
FPCx₂ : ∀ {X} → 𝓟 (Λ (↑ X))
FPCx₂ {X} t = Σ[ u ∈ Λ (↑ X) ] (t ⟶β⋆ u × t ⟶β⋆ app (var o) u)

-- These definitions are equivalent 
FPCx⊆FPCx₂ : ∀ {X} → FPCx {X} ⊆ FPCx₂ 
FPCx⊆FPCx₂ t (u ,, t→u , xt→u)
  with ⟶β⋆⊆⟶s xt→u 
... | red⟶s (appL⟶w (red⟶w ())) c
... | app⟶s (red⟶s (red⟶w ()) R+) c
... | app⟶s {t2 = v} var⟶s t→v = v ,, ⟶s⊆⟶β⋆ _ _ t→v , t→u

FPCx₂⊆FPCx : ∀ {X} → FPCx₂ {X} ⊆ FPCx
FPCx₂⊆FPCx t (u ,, t→u , t→xu) = app (var o) u ,, t→xu , appR⟶β⋆ t→u (var o)

FPC→FPCx : ∀ {X} (Y Z : Λ X) → Y ⟶β⋆ Z → app SI Y ⟶β⋆ Z → Σ[ Z ∈ Λ (↑ X) ] (Y ⟶w⋆ abs Z × Z ∈ FPCx)
FPC→FPCx Y Z Y→Zβ SIY→Zβ
  with ⟶β⋆⊆⟶s Y→Zβ | ⟶β⋆⊆⟶s SIY→Zβ 
... | Y→Z | app⟶s {s2 = Z1} {t2 = Z2} SI→Z1 SI→Z2 = f
  where f : _ 
        f with ⟶s\⟶s SI→Z2 Y→Z 
        ... | (u ,, Z1→u , Z1Z2→u) with ⟶sNF SI→Z1 SI∈NF 
        ... | refl 
          with ⟶s-WHNF (⟶s!⟶s Y→Z (red⟶s (red⟶w (redex refl)) refl⟶s)) abs⊆WHNF
        ... | v ,, Y→v , (v∈WHNF , red⟶s x v→xZ2x) = ∅ (v∈WHNF _ x)
        ... | v ,, Y→v , (v∈WHNF , abs⟶s {r1 = r1} v→xZ2x) 
          with ⟶s\⟶w⋆ (app⟶s (map⟶s i (⟶s!⟶s Y→Z Z1Z2→u)) var⟶s) 
                      (appL⟶w⋆ (map⟶w⋆ i Y→v) ⋆!⋆ (red⟶w (redex (~ eq)) ,⋆ ε⋆))
                        where eq = bind-unit0 r1 ~! bind-nat₁ (io𝓟 _ (λ x → refl) refl) r1
        ... | (w ,, ux→w , r1→w) = r1 ,, Y→v , (FPCx₂⊆FPCx _ v∈FPCx)
          where Z2x→w = ⟶s!⟶s (app⟶s (map⟶s i Z1→u) var⟶s) (⟶w⋆!⟶s ux→w refl⟶s)
                r1→xw = ⟶s⊆⟶β⋆ r1 _ (⟶s!⟶s v→xZ2x (app⟶s var⟶s Z2x→w)) 
                v∈FPCx = w ,, ⟶s⊆⟶β⋆ r1 w r1→w , r1→xw
... | Y→Z | red⟶s (red⟶w (redex refl)) (red⟶s (red⟶w ()) s→Z)
... | Y→Z | red⟶s (appL⟶w (red⟶w ())) s→Z
... | Y→Z | red⟶s (red⟶w (redex refl)) (abs⟶s {r2 = r2} s→Z) 
  with ⟶sabs Y→Z
... | (r ,, Y→λr , r→r2) 
  with s→Z 
... | red⟶s (appL⟶w (red⟶w ())) c
... | app⟶s (red⟶s (red⟶w ()) c) c₁
... | app⟶s {t2 = t2} var⟶s Yx→t2 
  with ⟶s\⟶w⋆ Yx→t2 (appL⟶w⋆ (map⟶w⋆ i Y→λr) ⋆!⋆ (red⟶w (redex refl) ,⋆ ε⋆))
... | u ,, t2→u , q→u 
      = r ,, Y→λr , r∈FPCx 
  where xt2→xu : app (var o) t2 ⟶s app (var o) u
        xt2→xu = app⟶s var⟶s (⟶β⋆⊆⟶s (⊆⋆ (λ _ _ → ⟶w⊆⟶β) t2 u t2→u))
        r→xu : r ⟶s app (var o) u
        r→xu = ⟶s!⟶s r→r2 xt2→xu 
        eq = bind-unit0 r ~! bind-nat₁ (io𝓟 _ (λ x → refl) refl) r
        r→q = eq ≡!⟶s refl⟶s
        xr→xu = app⟶s var⟶s (⟶s!⟶s r→q q→u)
        r∈FPCx : r ∈ FPCx
        r∈FPCx = app (var o) u ,, ⟶s⊆⟶β⋆ r (app (var o) u) r→xu , ⟶s⊆⟶β⋆ _ _ xr→xu
 
FPC→FPCx₂ : ∀ {X} (Y : Λ X) → Y ∈ FPC → Σ[ Z ∈ Λ (↑ X) ] (Y ⟶w⋆ abs Z × Z ∈ FPCx₂)
FPC→FPCx₂ Y (t ,, Y→t , δY→t) 
  with FPC→FPCx Y t Y→t δY→t
... | (Z ,, Y→Z , Z∈FPCx) = Z ,, Y→Z , FPCx⊆FPCx₂ Z Z∈FPCx

{-
FPC-Case4-0 : ∀ {X} (Y : Λ X) → Y ∈ FPC → app Y SI ⟶β⋆ Y → 
                Σ[ Z ∈ Λ (↑ X) ] (Z ∈ FPCx × app (Λ→i (Z [ SI ]ₒ)) (var o) ⟶s Z)
FPC-Case4-0 Y Y∈FPC YSI→Y 
  with FPC→FPCx₂ Y Y∈FPC
... | (Z ,, Y→λZ , Z∈FPCx@(Z1 ,, Z→βZ1 , Z→βxZ1))
  with ⟶s-WHNF (⟶β⋆⊆⟶s Z→βxZ1) (λ { u (appL⟶w (red⟶w ()))})
... | var x ,, Z→wxZ1 , (xZ1∈WFPC , red⟶s (red⟶w ()) Z0→sxZ1)
... | abs Z0 ,, Z→wxZ1 , (xZ1∈WFPC , red⟶s (red⟶w ()) Z0→sxZ1)
... | app Z0 Z2 ,, Z→wxZ1 , (xZ1∈WFPC , red⟶s w Z0→sxZ1) = ∅ (xZ1∈WFPC _ w)
... | app Z0 Z2 ,, Z→wxZ1 , (xZ1∈WFPC , app⟶s (red⟶s w Z0→sxZ1) Z0→sxZ2) = ∅ (xZ1∈WFPC _ (appL⟶w w))
... | app (.var o) Z2 ,, Z→wxZ1 , (xZ1∈WFPC , app⟶s var⟶s Z0→sxZ2) 
  with ⟶s\⟶w⋆ S W where 
    Yδ→δZ2[δ] : app Y SI ⟶w⋆ app SI (Z2 [ SI ]ₒ)
    Yδ→δZ2[δ] = appL⟶w⋆ Y→λZ ⋆!⋆ (red⟶w (redex refl) ,⋆ bind⟶w⋆ (io var SI) Z→wxZ1)
    W : app (Λ→i (app Y SI)) (var o) ⟶w⋆ app (var o) (app (Λ→i (Z2 [ SI ]ₒ)) (var o))
    W = appL⟶w⋆ (map⟶w⋆ i Yδ→δZ2[δ]) ⋆!⋆ SI⟶w
    e = bind-nat₁ (io𝓟 _ (λ x → refl) refl ) Z ~! bind-unit0 Z
    S1 = app⟶s (map⟶s i (⟶β⋆⊆⟶s YSI→Y)) var⟶s
    S2 = ⟶w⋆!⟶s (appL⟶w⋆ (map⟶w⋆ i Y→λZ) ⋆!⋆ (red⟶w (redex e) ,⋆ Z→wxZ1)) refl⟶s
    S : app (Λ→i (app Y SI)) (var o) ⟶s app (var o) Z2
    S = ⟶s!⟶s S1 S2
... | .(app (var o) Z2) ,, ε⋆ , red⟶s (appL⟶w (red⟶w ())) xZ2x→xu
... | .(app (var o) Z2) ,, ε⋆ , app⟶s (red⟶s (red⟶w ()) xZ2x→xu) xZ2x→xu₁
... | u ,, (appL⟶w (red⟶w ()) ,⋆ u→xu) , xZ2x→xu
... | .(app (var o) Z2) ,, ε⋆ , app⟶s var⟶s R 
  with ⟶s\⟶w⋆ (⟶β⋆⊆⟶s Z→βZ1) Z→wxZ1
... | u ,, Z1→u , xZ2→u = Z2 ,, u∈FPCx , R
  where u∈FPCx = u ,, (⟶s⊆⟶β⋆ _ _ Z0→sxZ2 ⋆!⋆ ⊆⋆ (λ _ _ → ⟶w⊆⟶β) Z1 u Z1→u) , ⟶s⊆⟶β⋆ _ _ xZ2→u
-}

SI-wred-lemma : ∀ {X} (Y Z : Λ (↑ X)) → app (Λ→i (Y [ SI ]ₒ)) (var o) ⟶s Y 
                             → Y ⟶w Z → app (Λ→i (Z [ SI ]ₒ)) (var o) ⟶s Z
SI-wred-lemma Y Z R Y→Z 
  with ⟶s\⟶w R (appL⟶w (map⟶w i (bind⟶w (io var SI) Y→Z)))
... | u ,, εʳ , Y→u = ⟶s!⟶s Y→u (red⟶s Y→Z refl⟶s)
... | u ,, axʳ W , Y→u 
  with ⟶w-unique-tgt Y→Z W 
... | refl = Y→u

SI-wred*-lemma : ∀ {X} (Y Z : Λ (↑ X)) → app (Λ→i (Y [ SI ]ₒ)) (var o) ⟶s Y 
                        → (_⟶w_ ⋆) Y Z → app (Λ→i (Z [ SI ]ₒ)) (var o) ⟶s Z
SI-wred*-lemma {X} Y Z R ε⋆ = R
SI-wred*-lemma {X} Y Z R (w ,⋆ W) = SI-wred*-lemma _ Z (SI-wred-lemma Y _ R w) W

o∉Λ→i : ∀ {X} {s : Λ X} → Λ→i s ⟶s var o → ⊥ 
o∉Λ→i {X} {var x} (red⟶s (red⟶w ()) R)
o∉Λ→i {X} {abs s} (red⟶s (red⟶w ()) R)
o∉Λ→i {X} {app s1 s2} (red⟶s W R) 
  with unmap⟶w i W 
... | (t0 ,, s1s2→t0 , refl) = o∉Λ→i R

var∈psNF : ∀ {X} {t : Λ X} {x : X} → var x ⟶ps t → t ≡ var x 
var∈psNF (var⟶ps ε⋆) = refl
var∈psNF (var⟶ps (red⟶w () ,⋆ x₁))
var∈psNF (app⟶ps (red⟶w () ,⋆ x₁) R R₁)
var∈psNF (abs⟶ps (red⟶w () ,⋆ x₁) R)

⟶psvar : ∀ {X} {s : Λ X} {x : X} → s ⟶ps var x → s ⟶w⋆ var x 
⟶psvar (var⟶ps W) = W

open import LambdaPredicates

SI⟶w2 : ∀ {X} {t : Λ (↑ X)} → app (app SI t) (var o) ⟶w⋆ app (var o) (app t (var o))
SI⟶w2 = appL⟶w (red⟶w (redex refl)) ,⋆ (red⟶w (redex e) ,⋆ ε⋆)
    where e = cong2 app refl (cong2 app (bind-lift2 (var o) _) refl)

SI-wred*-lemma2b : ∀ {X} (Y Y' Z : Λ (↑ X)) → app (app SI (Λ→i (Y [ SI ]ₒ))) (var o) ⟶s app (var o) Z
                     → Y ⟶w⋆ app (var o) Y' 
                     →  Σ[ Z' ∈ Λ (↑ X) ] (Z ⟶w⋆ Z' × (app (app SI (Λ→i (Y' [ SI ]ₒ))) (var o) ⟶s Z'))
--                     → app (app SI (Λ→i (Y' [ SI ]ₒ))) (var o) ⟶s Z
SI-wred*-lemma2b Y Y' Z R1 R2 
  with ⟶s-WHNF R1 appvar⊆WHNF 
... | Y0 ,, R3 , (Y0∈WHNF , Y0→Z)
  with ⟶w⋆-WHNF SI⟶w2 R3 Y0∈WHNF
... | appL⟶w (red⟶w ()) ,⋆ xYx→Y0
... | ε⋆ 
  with Y0→Z 
... | red⟶s (appL⟶w (red⟶w ())) c
... | app⟶s (red⟶s (red⟶w ()) c) c₁
... | app⟶s var⟶s Yx→Z = ⟶s\⟶w⋆ Yx→Z (appL⟶w⋆ (map⟶w⋆ i (bind⟶w⋆ (io var SI) R2)))

SI-FPC-lemma' : ∀ {X} (Y Y' : Λ (↑ X)) → Y ⟶w⋆ app (var o) Y' →
                     ∀ Z → Y ⟶s Z → Y' ⟶s Z → app (app SI (Λ→i (Y' [ SI ]ₒ))) (var o) ⟶s app (var o) Z → ⊥
SI-FPC-lemma' Y Y' (_,⋆_ {y = Y0} R0 R1) Z R2
  with ⟶s\⟶w R2 R0
... | Y2 ,, εʳ , Y0→Y2 = SI-FPC-lemma' Y0 Y' R1 Z Y0→Y2 
... | (Y2 ,, axʳ Z→Y2 , Y0→Y2) = λ R3 R4 →
  SI-FPC-lemma' Y0 Y' R1 Y2 Y0→Y2 (⟶s!⟶w R3 Z→Y2) (⟶s!⟶s R4 (app⟶s refl⟶s (red⟶s Z→Y2 refl⟶s)))
SI-FPC-lemma' Y Y' ε⋆ Z (red⟶s (appL⟶w (red⟶w ())) R2) R3 R4
SI-FPC-lemma' Y Y' ε⋆ Z (app⟶s (red⟶s (red⟶w ()) R2) R5) R3 R4
SI-FPC-lemma' .(app (var o) Y') Y' ε⋆ Z (app⟶s {t2 = Z2} var⟶s R5) R3 R4
  with ⟶s-WHNF R3 appvar⊆WHNF 
... | Y0 ,, Y'→Y0 , (Y0∈WHNF , red⟶s W Y0→xt2) = Y0∈WHNF _ W
... | Y0 ,, Y'→Y0 , (Y0∈WHNF , app⟶s {s1 = Y1} {t1 = Z1} Y0→xt2 Y0→xt3)
  with (SI-wred*-lemma2b Y' Z1 (app (var o) Z2) R4 W')
     where W = Y'→Y0 ⋆!⋆ appL⟶w⋆ (var→w Y0→xt2) 
           W' = Y'→Y0 ⋆!⋆ appL⟶w⋆ (var→w Y0→xt2)
... | Z3 ,, Z2→Z3 , R6 rewrite ~ (WHNF⟶w⋆≡ Z2→Z3 appvar⊆WHNF) = SI-FPC-lemma' Y' Z1 W Z2 R5 Y0→xt3 R6
   where W = Y'→Y0 ⋆!⋆ appL⟶w⋆ (var→w Y0→xt2)

SI-FPCx₀ : ∀ {X} {Y0 Y1 Z0 : Λ (↑ X)} → 
            Y0 ⟶w⋆ app (var o) Y1 → 
            Y0 ⟶s Z0 → 
            Y1 ⟶s Z0 → 
            app (Λ→i (Y1 [ SI ]ₒ)) (var o) ⟶s Z0 → 
            ⊥ 
SI-FPCx₀ {X} {Y0} {Y1} {Z0} Y0→xY1 Y0→Z0 Y1→Z0 R
  with ⟶s\⟶w⋆ Y0→Z0 Y0→xY1 
... | Z1 ,, Z0→Z1 , red⟶s (appL⟶w (red⟶w ())) xY1→Z1
... | Z1 ,, Z0→Z1 , app⟶s (red⟶s (red⟶w ()) xY1→Z1) xY1→Z2
... | Z1 ,, Z0→Z1 , app⟶s {t2 = Z2} var⟶s xY1→Z2
  = SI-FPC-lemma' Y0 Y1 Y0→xY1 (app (var o) Z2) (⟶s!⟶w⋆ Y0→Z0 Z0→Z1) (⟶s!⟶w⋆ Y1→Z0 Z0→Z1)
                 (⟶w⋆!⟶s SI⟶w (app⟶s var⟶s (⟶s!⟶w⋆ R Z0→Z1)))

SI-FPC : ∀ {X} (Y : Λ X) → Y ∈ FPC → Y =β app Y SI → ⊥ 
SI-FPC Y Y∈FPC (Z ,, Y→Z , Yδ→Z) 
  with FPC→FPCx₂ Y Y∈FPC 
... | (Y0 ,, Y→λY0 , (Z0 ,, Y0→Z0 , Y0→xZ0))
  with ⟶s-WHNF (⟶β⋆⊆⟶s Y0→xZ0) (λ {_ (appL⟶w (red⟶w ()))})
... | Y1 ,, Y0→Y1 , (Y1∈WHNF , red⟶s Y1→Y1' Y1'→Z1) = Y1∈WHNF _ Y1→Y1'
... | Y1 ,, Y0→Y1 , (Y1∈WHNF , app⟶s (red⟶s W Y1→Z1) Y1→Z0) = Y1∈WHNF _ (appL⟶w W)
... | (app (var o) Y1) ,, Y0→Y1 , (Y1∈WHNF , app⟶s var⟶s Y1→Z2) 
  with ⟶s\⟶w⋆ (⟶β⋆⊆⟶s Y→Z) Y→λY0 
... | U ,, Z→U , red⟶s (red⟶w ()) λY0→U
... | abs U ,, Z→λU , abs⟶s Y0→U0
  with appSI (⟶β⋆⊆⟶s Yδ→Z) Y→λY0 
... | (Z' ,, Z→Z' , Y0[SI]→Z') 
  with ⟶w⋆-WHNF Z→Z' Z→λU abs⊆WHNF
... | Z'→λU 
  with appL⟶w⋆ Y→λY0 ⋆!⋆ (red⟶w (redex refl) ,⋆ bind⟶w⋆ (io var SI) Y0→Y1)
... | YSI→SIY1[SI] 
  with ⟶s\⟶w⋆ (⟶β⋆⊆⟶s (Yδ→Z ⋆!⋆ ⟶w⋆⊆⟶β⋆ (Z→Z' ⋆!⋆ Z'→λU))) YSI→SIY1[SI] 
... | U0 ,, (W ,⋆ λU→U0) , SIY1[SI]→U = ∅ (abs⊆WHNF _ W)
... | .(abs U) ,, ε⋆ , SIY1[SI]→U
  with ⟶s\⟶s (⟶β⋆⊆⟶s Y0→xZ0) Y0→U0
... | W ,, red⟶s (appL⟶w (red⟶w ())) xZ0→W , U→W
... | W ,, app⟶s (red⟶s (red⟶w ()) xZ0→W) xZ0→W₁ , U→W
... | app (var o) W ,, app⟶s var⟶s Z0→W , U→W
  with ⟶s\⟶w⋆ (app⟶s (map⟶s i (⟶s!⟶s SIY1[SI]→U (abs⟶s U→W))) var⟶s) SI⟶w
... | V ,, Ux→V , red⟶s (appL⟶w (red⟶w ())) xUx→V
... | V ,, Ux→V , app⟶s (red⟶s (red⟶w ()) xUx→V) xUx→V₁
... | V ,, (appL⟶w (red⟶w ()) ,⋆ Ux→V) , app⟶s var⟶s xUx→V₁
... | .(app (var o) _) ,, (red⟶w (redex refl) ,⋆ (appL⟶w (red⟶w ()) ,⋆ Ux→V')) , app⟶s var⟶s Ux→V
... | .(app (var o) (Λ→ (↑→ i) W [ io var (var o) ])) ,, (red⟶w (redex refl) ,⋆ ε⋆) , app⟶s var⟶s Ux→V 
  = SI-FPCx₀ {Y0 = Y0} {Y1} {W} Y0→Y1 (⟶s!⟶s (⟶β⋆⊆⟶s Y0→Z0) Z0→W) (⟶s!⟶s Y1→Z2 Z0→W) 
            (⟶s!⟶s Ux→V (e ≡!⟶s refl⟶s))
            where e = bind-nat₁ (io𝓟 _ (λ x → refl) refl) W ~! bind-unit0 W



{-
SI-FPC-case4 : ∀ {X} (Y Z : Λ (↑ X)) → app (Λ→i Y [ SI ]ₒ) (var o) ⟶ps Y →
                   Y ⟶ps app (var o) Z → Y ⟶ps Z → ⊥ 
SI-FPC-case4 Y Z Y[δ]x→Y Y→xZ (var⟶ps {x = y} Y→y) 
  with ⟶ps\⟶w⋆ Y→xZ Y→y
... | u ,, (appL⟶w (red⟶w ()) ,⋆ xZ→u) , var⟶ps ε⋆
... | u ,, xZ→u , var⟶ps (red⟶w () ,⋆ x₁)
... | u ,, xZ→u , app⟶ps (red⟶w () ,⋆ y→s1t1) y→xZ1 y→xZ2
... | u ,, xZ→u , abs⟶ps (red⟶w () ,⋆ x₁) y→xZ 
SI-FPC-case4 Y Z Y[δ]x→Y (app⟶ps W (var⟶ps s1→x) Y→xZ2) (abs⟶ps V Y→Z)
  with ⟶w⋆-TP V W 
... | in1 (U ,⋆ _) = abs⊆WHNF _ U
... | in2 (s1t1→y ,⋆ y→lr1)
  with ⟶w⋆-WHNF (s1t1→y ,⋆ ε⋆) (appL⟶w⋆ s1→x) (λ { u (appL⟶w (red⟶w ())) })
... | y→xt1
  with ⟶w⋆-TP y→lr1 y→xt1
... | in1 (red⟶w () ,⋆ x₁)
... | in2 (appL⟶w (red⟶w ()) ,⋆ x₁)
SI-FPC-case4 Y Z Y[δ]x→Y Y→xZ (app⟶ps {s1 = s1} {s2} {t1} {t2} ε⋆ s1→s2 t1→t2) = {! !}
SI-FPC-case4 (var x) Z Y[δ]x→Y Y→xZ (app⟶ps {s1 = s1} {s2} {t1} {t2} (_,⋆_ {y = Y'} (red⟶w ()) Y'→s1t1) s1→s2 t1→t2)
SI-FPC-case4 (abs Y) Z Y[δ]x→Y Y→xZ (app⟶ps {s1 = s1} {s2} {t1} {t2} (_,⋆_ {y = Y'} (red⟶w ()) Y'→s1t1) s1→s2 t1→t2)
-- SI-FPC-case4 (app Y1 Y2) Z Y[δ]x→Y Y→xZ (app⟶ps {s1 = s1} {s2} {t1} {t2} (_,⋆_ {y = Y'} Y→Y' Y'→s1t1) s1→s2 t1→t2) = {!  !}
SI-FPC-case4 (app Y1 Y2) Z Y[δ]x→Y (app⟶ps ε⋆ (var⟶ps x) Y→xZ₁) (app⟶ps {s1 = s1} {s2} {t1} {t2} (_,⋆_ {y = Y'} Y→Y' Y'→s1t1) s1→s2 t1→t2) = {!  !}
SI-FPC-case4 (app Y1 Y2) Z Y[δ]x→Y (app⟶ps (x ,⋆ x₁) Y→xZ Y→xZ₁) (app⟶ps {s1 = s1} {s2} {t1} {t2} (_,⋆_ {y = Y'} Y→Y' Y'→s1t1) s1→s2 t1→t2) = {! !}
-}

{-
SI-FPC-mix : ∀ {X} (Y Z : Λ (↑ X)) → Y ⟶s Z → Y ⟶ps app (var o) Z → app (Λ→i Y [ SI ]ₒ) (var o) ⟶ps app (var o) Z → ⊥ 
SI-FPC-mix Y Z var⟶s y→xy _ with var∈psNF y→xy 
... | ()
SI-FPC-mix Y Z (abs⟶s Y→Z) (app⟶ps (red⟶w () ,⋆ x₁) R R₁)
-- SI-FPC-mix Y Z (red⟶s {s = Y'} W Y'→Z) = λ Y→xZ R → SI-FPC-mix Y' Z Y'→Z {! !} {! !}
SI-FPC-mix Y Z (red⟶s {s = Y'} W0 Y'→Z) (app⟶ps W1 (var⟶ps s1→x) t1→Z) R
  with ⟶w⋆-WHNF (W0 ,⋆ ε⋆) (W1 ⋆!⋆ appL⟶w⋆ s1→x) (λ { u (appL⟶w (red⟶w ())) })
... | Y'→xt1 with R 
... | (app⟶ps ε⋆ (var⟶ps r1→x) r2→Z) rewrite var∈psNF r2→Z = contra where 
  contra : ⊥  
  contra with ⟶w⋆-WHNF (⟶psvar (⟶s⊆⟶ps Y'→Z)) Y'→xt1 (λ {u (appL⟶w (red⟶w ()))})
  ... | red⟶w () ,⋆ c
... | (app⟶ps (W3 ,⋆ Ws) (var⟶ps r1→x) r2→Z) rewrite ⟶w-unique-tgt W3 (appL⟶w (bind⟶w (io var SI) (map⟶w i W0)))
  = SI-FPC-mix Y' Z Y'→Z (app⟶ps Y'→xt1 (var⟶ps ε⋆) t1→Z) (app⟶ps Ws (var⟶ps r1→x) r2→Z)
SI-FPC-mix .(app s1 t1) .(app s2 t2) (app⟶s {s1 = s1} {s2} {t1} {t2} s1→s2 t1→t2) = {! !}

SI-FPC-ps : ∀ {X} (Y Z : Λ (↑ X)) → app (Λ→i Y [ SI ]ₒ) (var o) ⟶ps app (var o) Z →
                   Y ⟶ps app (var o) Z → Y ⟶ps Z → ⊥ 
SI-FPC-ps Y Z Y[δ]x→xZ Y→xZ (var⟶ps {x = y} Y→y) 
  with ⟶ps\⟶w⋆ Y→xZ Y→y
... | u ,, (appL⟶w (red⟶w ()) ,⋆ xZ→u) , var⟶ps ε⋆
... | u ,, xZ→u , var⟶ps (red⟶w () ,⋆ x₁)
... | u ,, xZ→u , app⟶ps (red⟶w () ,⋆ y→s1t1) y→xZ1 y→xZ2
... | u ,, xZ→u , abs⟶ps (red⟶w () ,⋆ x₁) y→xZ 
SI-FPC-ps Y Z Y[δ]x→xZ (app⟶ps W (var⟶ps s1→x) Y→xZ2) (abs⟶ps V Y→Z)
  with ⟶w⋆-TP V W 
... | in1 (U ,⋆ _) = abs⊆WHNF _ U
... | in2 (s1t1→y ,⋆ y→lr1)
  with ⟶w⋆-WHNF (s1t1→y ,⋆ ε⋆) (appL⟶w⋆ s1→x) (λ { u (appL⟶w (red⟶w ())) })
... | y→xt1
  with ⟶w⋆-TP y→lr1 y→xt1
... | in1 (red⟶w () ,⋆ x₁)
... | in2 (appL⟶w (red⟶w ()) ,⋆ x₁)
SI-FPC-ps Y .(app s2 t2) Y[δ]x→xZ Y→xZ (app⟶ps {s1 = s1} {s2} {t1} {t2} W s1→s2 t1→t2) = ?
-}
{-
SI-FPC-ps Y Z Y[δ]x→xZ (app⟶ps ε⋆ (var⟶ps ε⋆) Y→xZ₁) (app⟶ps {s1 = s1} {s2} {t1} {t2} ε⋆ s1→s2 t1→t2) rewrite var∈psNF s1→s2
  with Y[δ]x→xZ 
... | app⟶ps ε⋆ c (app⟶ps (x ,⋆ x₁) c₁ c₂) = var⊆WHNF _ x
... | app⟶ps (appL⟶w (appL⟶w x) ,⋆ x₁) c c₁ = var⊆WHNF _ x
SI-FPC-ps Y Z Y[δ]x→xZ (app⟶ps (_,⋆_ {y = v} s1t1→v v→xt3) (var⟶ps ε⋆) Y→xZ₁) (app⟶ps {s1 = s1} {s2} {t1} {t2} ε⋆ s1→s2 t1→t2) = {!  !}
SI-FPC-ps Y Z Y[δ]x→xZ (app⟶ps Y→s3t3 (var⟶ps (x ,⋆ s3→x)) Y→xZ₁) (app⟶ps {s1 = s1} {s2} {t1} {t2} ε⋆ s1→s2 t1→t2) = {! !}
SI-FPC-ps Y Z (app⟶ps {s1 = v1} {v2} W0 (var⟶ps v1→x) v2→s2t2) (app⟶ps {s1 = s3} {t1 = t3} Y→s3t3 (var⟶ps s3→x) t3→s2t2) (app⟶ps {s1 = s1} {s2} {t1} {t2} (_,⋆_ {y = u} W Ws) s1→s2 t1→t2)
  = SI-FPC-ps u Z R1 R2 (app⟶ps Ws s1→s2 t1→t2) where 
    u→xt3 : u ⟶w⋆ app (var o) t3  
    u→xt3 = ⟶w⋆-WHNF (W ,⋆ ε⋆) (Y→s3t3 ⋆!⋆ appL⟶w⋆ s3→x) (λ { u (appL⟶w (red⟶w ())) })
    R0 : app (Λ→i Y [ SI ]ₒ) (var o) ⟶w⋆ app (Λ→i u [ SI ]ₒ) (var o)
    R0 = appL⟶w⋆ (bind⟶w⋆ (io var SI) (map⟶w⋆ i (W ,⋆ ε⋆)))
    R1 : app (Λ→i u [ SI ]ₒ) (var o) ⟶ps app (var o) (app s2 t2)
    R1 = app⟶ps (⟶w⋆-WHNF R0 (W0 ⋆!⋆ appL⟶w⋆ v1→x) λ { u (appL⟶w (red⟶w ())) }) (var⟶ps ε⋆) v2→s2t2
    R2 : u ⟶ps app (var o) (app s2 t2)
    R2 = app⟶ps u→xt3 (var⟶ps ε⋆) t3→s2t2
-}

{-  with ⟶w⋆-WHNF W (Y→s3t3 ⋆!⋆ appL⟶w⋆ s3→x) (λ { u (appL⟶w (red⟶w ()))})
... | s1t1→xt3 = {! !}
-}
{-
-- SI-FPC-ps (var x) Z Y[δ]→xZ Y→xZ (app⟶ps {s1 = s1} {s2} {t1} {t2} (x→y ,⋆ Y→s1t1) s1→s2 t1→t2) = var⊆WHNF _ x→y
-- SI-FPC-ps (abs Y0) Z Y[δ]→xZ Y→xZ (app⟶ps {s1 = s1} {s2} {t1} {t2} (lY0→y ,⋆ Y→s1t1) s1→s2 t1→t2) = abs⊆WHNF _ lY0→y
-- SI-FPC-ps (app Y1 Y2) Z Y[δ]→xZ Y→xZ (app⟶ps {s1 = s1} {s2} {t1} {t2} Y→s1t1 s1→s2 t1→t2) = {! !}
-}
{-
contr Y[δ]→xZ 
  where 
  s1t1→x$s2t2 : app s1 t1 ⟶w⋆ app (var o) (app s2 t2)
  s1t1→x$s2t2 = {!  !}
  contr : ¬ (Λ→i Y [ SI ]ₒ) ⟶ps app (var o) Z 
  contr R = ?
-}  


{-
-- why do we even need t1 and t2 here???
SI-FPCx-lemma : ∀ {X} {s1 t1 s2 t2 : Λ (↑ X)} {Y}
                  → s1 ⟶s t1 → s2 ⟶s t2 → app s1 s2 [ SI ]ₒ ⟶w Y 
                  → s1 ≡ var o ⊔ Σ[ t ∈ Λ (↑ X) ] (app s1 s2 ⟶w t × Y ≡ t [ SI ]ₒ)
SI-FPCx-lemma {X} {var y} {t1} {s2} {t2} (red⟶s (red⟶w ()) s1t1) s2t2 (red⟶w x)
SI-FPCx-lemma {X} {var o} {t1} {s2} {t2} var⟶s s2t2 (red⟶w x) = in1 refl
SI-FPCx-lemma {X} {abs s1} {t1} {s2} {t2} s1t1 s2t2 (red⟶w (redex refl)) 
  = in2 (s1 [ s2 ]ₒ ,, red⟶w (redex refl) , ~ (subst-lemma s1 s2 (io var SI)))
SI-FPCx-lemma {X} {var (i x)} {t1} {s2} {t2} s1t1 s2t2 (appL⟶w (red⟶w ()))
SI-FPCx-lemma {X} {var o} {t1} {s2} {t2} s1t1 s2t2 (appL⟶w s12dY) = in1 refl
SI-FPCx-lemma {X} {abs s1} {t1} {s2} {t2} s1t1 s2t2 (appL⟶w (red⟶w ()))
SI-FPCx-lemma {X} {app s1 s3} {t1} {s2} {t2} s1t1 s2t2 (appL⟶w {t = u} s12dY)
--  with SI-FPCx-lemma {X} {s1} 
  = {! !}

-- Actually, it's just wrong.
SI-FPCx-lemma : ∀ {X} {s t : Λ (↑ X)} {Y} → app s t [ SI ]ₒ ⟶w Y → 
                      s ≡ var o ⊔ Σ[ u ∈ Λ (↑ X) ] (app s t ⟶w u × Y ≡ u [ SI ]ₒ)
SI-FPCx-lemma {X} {s} {t} {Y} W = {! !}
-}

{- 
-- SI-FPCx : ∀ {X} {Y Z : Λ (↑ X)} → app (Λ→i (Y [ SI ]ₒ)) (var o) ⟶s app (var o) Z → (Y ⟶s Z) → ⊥ 
SI-FPCx {X} {Y} {Z} (app⟶s R1 R2) Y→Z = o∉Λ→i R1
SI-FPCx {X} {Y} {Z} (red⟶s W1 R) (red⟶s W2 Y→Z) 
  rewrite ⟶w-unique-tgt W1 (appL⟶w (map⟶w i (bind⟶w (io var SI) W2)))
  = SI-FPCx R Y→Z
SI-FPCx {X} {Y} {Z} (red⟶s (appL⟶w (red⟶w ())) R) (var⟶s {x = i x})
SI-FPCx {X} {Y} {Z} (red⟶s (red⟶w (redex refl)) (red⟶s (red⟶w ()) R)) (var⟶s {x = o})
SI-FPCx {X} {Y} {Z} (red⟶s (appL⟶w (red⟶w ())) R) (var⟶s {x = o})
SI-FPCx {X} {Y} {Z} (red⟶s (red⟶w (redex refl)) R) (abs⟶s {r1} {r2} Y→Z)
  rewrite top-var {r = r1 [ lift (io var SI) ]} = {!  !} -- this is solvable; solution is Y=Z=λy.y(xy)
SI-FPCx {X} {Y} {Z} (red⟶s (appL⟶w (red⟶w ())) R) (abs⟶s Y→Z)
SI-FPCx {X} {Y} {app Z1 Z2} (red⟶s (appL⟶w {t = t} W) R) (app⟶s {s1 = s1} {t1 = t1} Y→Z1 Y→Z2) 
  with unmap⟶w i W 
... | Y1 ,, W1 , refl = {!  !}
--   with SI-FPCx-lemma Y→Z1 Y→Z2 W1 
-- ... | in1 refl = {!  !}
-- ... | in2 (s3 ,, s1s2→s3 , refl) = SI-FPCx {Y = s3} R {! !}
-}

{-
SI-FPCx : ∀ {X} {Y Z : Λ (↑ X)} → (Y ⟶s Z) → app (Λ→i (Y [ SI ]ₒ)) (var o) ⟶s app (var o) Z → ⊥ 
SI-FPCx {X} {var (i x)} {Z} (red⟶s (red⟶w ()) R2) _
SI-FPCx {X} {var (i x)} {Z} var⟶s (red⟶s (appL⟶w (red⟶w ())) R1) 
SI-FPCx {X} {var (i x)} {Z} var⟶s (app⟶s R1 (red⟶s (red⟶w ()) R2)) 
SI-FPCx {X} {var o} {Z} (red⟶s (red⟶w ()) R2) _
SI-FPCx {X} {var o} {Z} var⟶s (red⟶s (red⟶w (redex refl)) (red⟶s (red⟶w ()) R1)) 
SI-FPCx {X} {var o} {Z} var⟶s (red⟶s (appL⟶w (red⟶w ())) R1) 
SI-FPCx {X} {var o} {Z} var⟶s (app⟶s (red⟶s (red⟶w ()) R1) R2) 
SI-FPCx {X} {abs Y} {Z} R2 (red⟶s x R1) = {! !}  -- doable 
SI-FPCx {X} {abs Y} {Z} R2 (app⟶s R1 R3) = o∉Λ→i R1
SI-FPCx {X} {app Y1 Y2} {Z} (red⟶s x R1) R2 = {! !}  -- doable 
SI-FPCx {X} {app Y1 Y2} {Z} (app⟶s R1 R3) (app⟶s R2 (red⟶s (red⟶w ()) R4))
SI-FPCx {X} {app Y1 Y2} {.(app Z1 Z2)} (app⟶s {s2 = Z1} {t2 = Z2} R1 R3) (red⟶s {s = Z} W R) = {! !}  -- wtf?
-}

{-
SI-FPCx : ∀ {X} {Y0 Z0 : Λ (↑ X)} → 
            Y0 ⟶s Z0 → 
            Y0 ⟶s app (var o) Z0 → 
            ⊥ 
SI-FPCx Y0→Z0 (red⟶s x Y0→xZ0) R = {! !}

SI-FPCx {X} {Y0} {Z0} (red⟶s W1 Y0→Z0) (app⟶s {s1 = X0} {t1 = Y1} (red⟶s {s = X1} X0→X1 Y0→xZ0) Y0→xZ1) R 
  = {! SI-FPCx Y0→Z0 (app⟶s Y0→xZ0 Y0→xZ1)  !}
SI-FPCx {X} {Y0} {Z0} (app⟶s Y0→Z0 Y0→Z1) (app⟶s {s1 = X0} {t1 = Y1} (red⟶s {s = X1} X0→X1 Y0→xZ0) Y0→xZ1) R 
  = {! !}
SI-FPCx {X} {Y0} {Z0} Y0→Z0 (app⟶s {s1 = X0} {t1 = Y1} var⟶s Y0→xZ1) R = {! !}

SI-FPCx₀ : ∀ {X} {Y0 Y1 Z0 : Λ (↑ X)} → 
            Y0 ⟶w⋆ app (var o) Y1 → 
            Y0 ⟶s Z0 → 
            Y1 ⟶s Z0 → 
            app (Λ→i (Y1 [ SI ]ₒ)) (var o) ⟶s Z0 → 
            ⊥ 
-}

{-
SI-FPCx {X} {var x} {Y1} (W ,⋆ Y0→xY1) Y0→Z0 Y1→Z0 Y1[SI]x→Z0 = var⊆WHNF _ W
SI-FPCx {X} {abs Y0} {Y1} (W ,⋆ Y0→xY1) Y0→Z0 Y1→Z0 Y1[SI]x→Z0 = abs⊆WHNF _ W 
SI-FPCx {X} {app Y0 Y2} {Y1} {Z0} ε⋆ (red⟶s (appL⟶w W) Y0→Z0) Y1→Z0 Y1[SI]x→Z0 = var⊆WHNF _ W
SI-FPCx {X} {app Y0 Y2} {Y1} {Z0} ε⋆ (app⟶s (red⟶s W Y0→Z0) Y0→Z1) Y1→Z0 Y1[SI]x→Z0 = var⊆WHNF _ W
SI-FPCx {X} {app Y0 Y2} {Y1} {Z0} ε⋆ (app⟶s {t2 = Y3} var⟶s Y2→Y3) Y2→xY3 Y2[SI]x→xY3 
  with ⟶s-WHNF Y2→xY3 (λ { u (appL⟶w W) → var⊆WHNF _ W})
... | Y4 ,, Y2→Y4 , (Y4∈WHNF , red⟶s W! Y4→xY3) = Y4∈WHNF _ W!
... | Y4 ,, Y2→Y4 , (Y4∈WHNF , app⟶s (red⟶s W! Y4→xY3) Y4→xY4) = Y4∈WHNF _ (appL⟶w W!)
... | (app (var o) Y4) ,, Y2→xY4 , (Y4∈WHNF , app⟶s var⟶s Y4→xY4) 
  with ⟶s\⟶w⋆ Y2[SI]x→xY3 (appL⟶w⋆ (map⟶w⋆ i (bind⟶w⋆ (io var SI) Y2→xY4))  ⋆!⋆ SI⟶w)
... | (Z ,, xY3→Z , xY4[SI]x→Z)
  with WHNF⟶w⋆≡ xY3→Z (λ { u (appL⟶w W) → var⊆WHNF _ W }) | xY4[SI]x→Z 
... | refl | red⟶s (appL⟶w W) R = var⊆WHNF _ W
... | refl | app⟶s _ R = SI-FPCx {Y0 = Y2} {Y4} {Y3} Y2→xY4 Y2→Y3 Y4→xY4 R
SI-FPCx {X} {app Y0 Y2} {Y1} (_,⋆_ {y = Y0'} Y0→Y0' Y0'→xY1) Y0→Z0 Y1→Z0 Y1[SI]x→Z0 
  -- = f p1p2p3 where 
  --   f : Σ[ Z ∈ Λ (↑ X) ] ( (Y0' ⟶s Z) × ((Y1 ⟶s Z) × (app (Λ→i (Y1 [ SI ]ₒ)) (var o) ⟶s Z)) ) → ⊥
  --   f (Z ,, (P1 , (P2 , P3))) = SI-FPCx Y0'→xY1 P1 P2 P3 
  --   p1p2p3 = {!  !}
  with ⟶s\⟶w Y0→Z0 Y0→Y0'
... | Z1 ,, εʳ , Y0'→Z1 = SI-FPCx Y0'→xY1 Y0'→Z1 Y1→Z0 Y1[SI]x→Z0 
... | Z1 ,, axʳ W , Y0'→Z1 = SI-FPCx Y0'→xY1 Y0'→Z1 (⟶s!⟶s Y1→Z0 (red⟶s W refl⟶s)) (⟶s!⟶s Y1[SI]x→Z0 (red⟶s W refl⟶s))
-}

{-
xY[SI]→Y : ∀ {X} (Y : Λ (↑ X)) → app (Λ→i (app (var o) Y [ SI ]ₒ)) (var o) ⟶s app (var o) Y 
                               → app (Λ→i (Y [ SI ]ₒ)) (var o) ⟶s Y 
xY[SI]→Y Y (red⟶s {s = Z} (appL⟶w {t = t} (red⟶w (redex refl))) (red⟶s (red⟶w (redex refl)) R)) = {!   !}
xY[SI]→Y Y (red⟶s {s = Z} (appL⟶w {t = t} (red⟶w (redex refl))) (red⟶s (appL⟶w (red⟶w ())) R))
xY[SI]→Y Y (red⟶s {s = Z} (appL⟶w {t = t} (red⟶w (redex refl))) (app⟶s R (red⟶s (red⟶w ()) R₁)))
xY[SI]→Y Y (red⟶s {s = Z} (appL⟶w {t = t} (red⟶w (redex refl))) (app⟶s (red⟶s (red⟶w ()) R) var⟶s))
xY[SI]→Y Y (red⟶s {s = Z} (appL⟶w {t = t} (appL⟶w (red⟶w ()))) R)
xY[SI]→Y Y (app⟶s R (red⟶s (red⟶w ()) R₁))
xY[SI]→Y Y (app⟶s (red⟶s (red⟶w (redex refl)) (red⟶s (red⟶w ()) R)) var⟶s)
xY[SI]→Y Y (app⟶s (red⟶s (appL⟶w (red⟶w ())) R) var⟶s)
-}

{-
SI-sred-lemma : ∀ {X} (Y : Λ (↑ X)) → app (app SI (Λ→i (Y [ SI ]ₒ))) (var o) ⟶s app (var o) Y 
                                    → app (Λ→i (Y [ SI ]ₒ)) (var o) ⟶s Y 
SI-sred-lemma {X} Y (red⟶s (appL⟶w (red⟶w (redex refl))) (red⟶s (red⟶w (redex refl)) (red⟶s (appL⟶w (red⟶w ())) R)))
SI-sred-lemma {X} Y (red⟶s (appL⟶w (red⟶w (redex refl))) (red⟶s (red⟶w (redex refl)) (app⟶s (red⟶s (red⟶w ()) R) R₁)))
SI-sred-lemma {X} Y (red⟶s (appL⟶w (red⟶w (redex refl))) (red⟶s (red⟶w (redex refl)) (app⟶s var⟶s R₁))) = e ≡!⟶s R₁
  where e = cong2 app (~ (bind-lift2 (var o) (Λ→ i (Y [ io var SI ])))) refl
SI-sred-lemma {X} Y (red⟶s (appL⟶w (red⟶w (redex refl))) (red⟶s (appL⟶w (red⟶w ())) R))
SI-sred-lemma {X} Y (red⟶s (appL⟶w (red⟶w (redex refl))) (app⟶s (red⟶s (red⟶w ()) R) R₁))
SI-sred-lemma {X} Y (red⟶s (appL⟶w (appL⟶w (red⟶w ()))) R)
SI-sred-lemma {X} Y (app⟶s (red⟶s (red⟶w (redex refl)) (red⟶s (red⟶w ()) R1)) R2)
SI-sred-lemma {X} Y (app⟶s (red⟶s (appL⟶w (red⟶w ())) R1) R2)

SI-Lemma : ∀ {X} (Y Z : Λ (↑ X)) → Y ⟶s Z → Y ⟶s app (var o) Z → ¬ (app (Λ→i (Y [ SI ]ₒ)) (var o) ⟶s Y)
SI-Lemma (var x) Z Y→Z (red⟶s (red⟶w ()) Y→xZ) R
SI-Lemma (abs Y) Z Y→Z (red⟶s (red⟶w ()) Y→xZ) R
SI-Lemma (app Y1 Y2) Z (red⟶s {s = s1} w1 Y1Y2→Z) (red⟶s {s = s2} w2 Y1Y2→xZ) R rewrite ⟶w-unique-tgt w1 w2 = 
  -- SI-Lemma s1 Z Y1Y2→Z (transp (λ x → x ⟶s app (var o) Z) (⟶w-unique-tgt w2 w1) Y1Y2→xZ) (SI-wred-lemma (app Y1 Y2) s1 R w1)
  SI-Lemma s2 Z Y1Y2→Z Y1Y2→xZ (SI-wred-lemma (app Y1 Y2) s2 R w2) 
-- with ⟶w-unique-tgt w1 w2 
-- ... | refl = SI-Lemma s Z Y1Y2→Z Y1Y2→xZ (SI-wred-lemma (app Y1 Y2) s R w1) 
SI-Lemma (app Y1 Y2) Z (red⟶s (red⟶w (redex refl)) s→Z) (app⟶s (red⟶s (red⟶w ()) Y1→x) Y2→Z) R
SI-Lemma (app Y1 Y2) Z (red⟶s (appL⟶w {t = t} (red⟶w ())) s→Z) (app⟶s var⟶s Y2→Z) R
-- SI-Lemma (app Y1 Y2) Z (red⟶s (appL⟶w {t = t} w1) s→Z) (app⟶s (red⟶s w2 Y1→x) Y2→Z) R 
SI-Lemma (app Y1 Y2) Z (red⟶s (appL⟶w {t = t} w1) s→Z) (app⟶s (red⟶s w2 Y1→x) Y2→Z) R 
  -- the following might be better, after red⟶s-appL⟶w  normalization...
  -- = SI-Lemma (app Y1 Y2) Z (red⟶s (appL⟶w {t = t} w1) s→Z) (red⟶s (appL⟶w w2) (app⟶s Y1→x Y2→Z)) R 
   with ⟶w-unique-tgt w1 w2 
... | refl = SI-Lemma (app t Y2) Z s→Z (app⟶s Y1→x Y2→Z)
                      (SI-wred-lemma (app Y1 Y2) (app t Y2) R (appL⟶w w1))
                      
-- This is the intersting case: 
-- SI-Lemma (app Y1 Y2) (app Z1 Z2) (app⟶s Y1→Z1 Y2→Z2) Y1Y2→xZ R = {!  !}
SI-Lemma (app (var x) Y2) (app Z1 Z2) (app⟶s (red⟶s (red⟶w ()) Y1→Z1) Y2→Z2) Y1Y2→xZ R
SI-Lemma (app (var (i x)) Y2) (app Z1 Z2) (app⟶s var⟶s Y2→Z2) (red⟶s (appL⟶w (red⟶w ())) Y1Y2→xZ) R
SI-Lemma (app (var (i x)) Y2) (app Z1 Z2) (app⟶s var⟶s Y2→Z2) (app⟶s (red⟶s (red⟶w ()) Y1Y2→xZ) Y1Y2→xZ₁) R
SI-Lemma (app (var o) Y2) (app Z1 Z2) (app⟶s var⟶s Y2→Z2) (red⟶s (appL⟶w (red⟶w ())) Y1Y2→xZ) R
SI-Lemma (app (var o) Y2) (app Z1 Z2) (app⟶s var⟶s Y2→Z2) (app⟶s x→x Y2→xZ2) R 
  with R 
... | red⟶s (appL⟶w (red⟶w (redex refl))) (red⟶s (red⟶w (redex refl)) (red⟶s (appL⟶w (red⟶w ())) c))
... | red⟶s (appL⟶w (red⟶w (redex refl))) (red⟶s (red⟶w (redex refl)) (app⟶s (red⟶s (red⟶w ()) c) c₁))
-- ... | red⟶s (appL⟶w (red⟶w (redex refl))) (red⟶s (red⟶w (redex refl)) (app⟶s var⟶s c)) = {!  !}
... | red⟶s (appL⟶w (red⟶w (redex refl))) (red⟶s (red⟶w (redex refl)) (app⟶s var⟶s c)) = 
  SI-Lemma Y2 Z2 Y2→Z2 Y2→xZ2 (transp (λ z → z ⟶s Y2) e c)
     where e = cong2 app (bind-lift2 (var o) (Λ→ i (Y2 [ io var SI ]))) refl
... | red⟶s (appL⟶w (red⟶w (redex refl))) (red⟶s (appL⟶w (red⟶w ())) c)
... | red⟶s (appL⟶w (red⟶w (redex refl))) (app⟶s (red⟶s (red⟶w ()) c) c₁)
... | red⟶s (appL⟶w (appL⟶w (red⟶w ()))) c
... | app⟶s c (red⟶s (red⟶w ()) c₁)
SI-Lemma (app (var o) Y2) (app .(var o) Z2) (app⟶s var⟶s Y2→Z2) (app⟶s x→x (red⟶s (red⟶w ()) Y2→xZ2)) R | app⟶s c var⟶s
-- SI-Lemma (app (app Y1 Y3) Y2) (app Z1 Z2) (app⟶s Y1Y3→Z1 Y2→Z2) Y1Y3Y2→xZ R = {!   !}
SI-Lemma (app (app Y1 Y3) Y2) (app Z1 Z2) (app⟶s (red⟶s {s = s} V Y1Y3→Z1) Y2→Z2) (red⟶s {s = Y4} (appL⟶w {t = t} W) Y4→xZ) R 
  rewrite ⟶w-unique-tgt V W -- this should actually pass the termination checker -- it definitely IS terminating!
  = SI-Lemma (app t Y2) (app Z1 Z2) ? --  (app⟶s Y1Y3→Z1 Y2→Z2) 
            Y4→xZ
            (SI-wred-lemma (app (app Y1 Y3) Y2) (app t Y2) R (appL⟶w W))
SI-Lemma (app (app Y1 Y3) Y2) (app Z1 Z2) (app⟶s (app⟶s Y1Y3→Z1 Y1Y3→Z2) Y2→Z2) (red⟶s {s = Y4} (appL⟶w {t = t} W) Y4→xZ) R = {!  !}
--   = SI-Lemma (app t Y2) (app Z1 Z2) {!  !} Y4→xZ 
--              (SI-wred-lemma (app (app Y1 Y3) Y2) (app t Y2) R (appL⟶w W))
-- -- ... | c = {!  !}
--   with SI-wred-lemma (app (app Y1 Y3) Y2) (app t Y2) R (appL⟶w W) 
-- ... | R'
--   with ⟶s\⟶w Y1Y3→Z1 W 
-- ... | u ,, axʳ Z1→u , t→u = SI-Lemma t u t→u {!  !} {! !}
-- ... | u ,, axʳ Z1→u , t→u = SI-Lemma t u t→u {!  !} {! !}
-- ... | u ,, axʳ Z1→u , t→u = SI-Lemma (app t Y2) (app u Z2) (app⟶s t→u Y2→Z2) 
--                                   (⟶s!⟶s Y4→xZ (app⟶s refl⟶s (red⟶s (appL⟶w Z1→u) refl⟶s))) 
--                                   R'
  -- the following termination error shows we are induction on Y→Z first
-- ... | u ,, εʳ , t→u = SI-Lemma (app t Y2) (app Z1 Z2) (app⟶s t→u Y2→Z2) Y4→xZ R'
SI-Lemma (app (app Y1 Y3) Y2) (app Z1 Z2) Y1Y3Y2→xZ2@(app⟶s Y1Y3→Z1 Y2→Z2) (app⟶s Y1Y3→x Y2→Z1Z2) R 
  with ⟶s\⟶s Y1Y3→x Y1Y3→Z1 
... | u ,, red⟶s (red⟶w ()) x→u , Z1→u
... | u ,, var⟶s , Z1→u 
  with SI-wred*-lemma (app (app Y1 Y3) Y2) (app (var o) Y2) R (appL⟶w⋆ (var→w Y1Y3→x)) 
... | c =  SI-Lemma Y2 Z2 Y2→Z2 (⟶s!⟶s Y2→Z1Z2 (app⟶s Z1→u refl⟶s)) (SI-sred-lemma Y2 c)
SI-Lemma (app (abs Y1) Y2) (app Z1 Z2) (app⟶s (red⟶s (red⟶w ()) Y1→Z1) Y2→Z2) (red⟶s (red⟶w (redex refl)) Y1Y2→xZ) R
SI-Lemma (app (abs Y1) Y2) (app Z1 Z2) (app⟶s Y1→Z1 Y2→Z2) (red⟶s (appL⟶w (red⟶w ())) Y1Y2→xZ) R
SI-Lemma (app (abs Y1) Y2) (app Z1 Z2) (app⟶s Y1→Z1 Y2→Z2) (app⟶s (red⟶s (red⟶w ()) Y1Y2→xZ) Y1Y2→xZ₁) R
SI-Lemma (app (abs Y1) Y2) (app (.abs Z1) Z2) (app⟶s (abs⟶s {r2 = Z1} Y1→Z1) Y2→Z2) (red⟶s (red⟶w (redex refl)) Y1Y2→xZ) R
  -- = SI-Lemma (Y1 [ Y2 ]ₒ)  (Z1 [ Z2 ]ₒ) (⟶s[⟶s]ₒ Y1→Z1 Y2→Z2) (⟶s!⟶s Y1Y2→xZ (app⟶s var⟶s (red⟶s (red⟶w (redex refl)) refl⟶s)) ) ? 
  = SI-Lemma (Y1 [ Y2 ]ₒ)  (app (abs Z1) Z2) {!  !} Y1Y2→xZ 
             (SI-wred-lemma (app (abs Y1) Y2) (Y1 [ io var Y2 ]) R (red⟶w (redex refl)))
  -- = ?

FPC-Case4-0-Impossible : ∀ {X} (Y : Λ X) → Y ∈ FPC → app Y SI ⟶β⋆ Y → ⊥
FPC-Case4-0-Impossible Y Y∈FPC R 
  with FPC-Case4-0 Y Y∈FPC R
... | (Z ,, Z∈WFPCx , Zδx→Z) 
  with FPCx⊆FPCx₂ Z Z∈WFPCx 
... | (Z' ,, Z→Z' , Z→xZ') = SI-Lemma Z Z' (⟶β⋆⊆⟶s Z→Z') (⟶β⋆⊆⟶s Z→xZ') Zδx→Z
-}

-- OLD ATTEMPT 
--   with R 
-- ... | red⟶s R1 R2 = RecCall where 
--                 e0 = bind-map (Y1 [ lift (io var SI) ]) (Y2 [ io var SI ]) i ~! cong (Λ→ i) (~ (subst-lemma Y1 Y2 (io var SI)))
--                 Y→Z'  = (⟶s[⟶s]ₒ Y1→Z1 Y2→Z2) 
--                 Y→xZ' = (⟶s!⟶s Y1Y2→xZ (app⟶s var⟶s (red⟶s (red⟶w (redex refl)) refl⟶s)))
--                 R' = (⟶w-unique-tgt (appL⟶w (red⟶w (redex e0))) R1 ≡!⟶s ⟶s!⟶ₒ R2 (redex refl))
--                 RecCall = SI-Lemma (Y1 [ Y2 ]ₒ) (Z1 [ Z2 ]ₒ) Y→Z' Y→xZ' R'
-- ... | app⟶s R0 (red⟶s (red⟶w ()) R1)
-- SI-Lemma (app (abs Y1) Y2) (app (abs Z1) Z2) (app⟶s (abs⟶s {r2 = Z1} Y1→Z1) (red⟶s (red⟶w ()) Y2→Z2)) (red⟶s (red⟶w (redex refl)) Y1Y2→xZ) R | app⟶s R0 var⟶s
-- SI-Lemma (app (abs Y1) Y2) (app (abs Z1) Z2) (app⟶s (abs⟶s {r2 = Z1} Y1→Z1) var⟶s) (red⟶s (red⟶w (redex refl)) Y1Y2→xZ) R | app⟶s R0 var⟶s 
--   = {!  !}
--   with R0 
-- ... | red⟶s (appL⟶w (red⟶w ())) R1
-- ... | red⟶s (red⟶w (redex refl)) R1 with Y1 
-- ... | var x = {!  !}
-- ... | app V1 V2 = {!  !}
-- ... | abs V3 with Y1Y2→xZ 
-- ... | red⟶s (red⟶w ()) c

{-
SI-Lemma0 : ∀ {X} (Y Z : Λ (↑ X)) → Y ⟶s Z → app (var o) Y ⟶s Z → ¬ (app (Λ→i (Y [ SI ]ₒ)) (var o) ⟶s Y)
SI-Lemma0 (var x) Z (red⟶s (red⟶w ()) Y→Z) xY→Z R
SI-Lemma0 (var x) Z var⟶s (red⟶s (appL⟶w (red⟶w ())) xY→Z) R
SI-Lemma0 (abs Y) Z (red⟶s (red⟶w ()) Y→Z) xY→Z R
SI-Lemma0 (abs Y) Z (abs⟶s Y→Z) (red⟶s (appL⟶w (red⟶w ())) xY→Z) R
SI-Lemma0 (app Y1 Y2) (app Z1 Z2) (app⟶s Y1→Z1 Y2→Z2) (red⟶s (appL⟶w (red⟶w ())) xY1Y2→Z1Z2) R
SI-Lemma0 (app Y1 Y2) (app Z1 Z2) (app⟶s Y1→Z1 Y2→Z2) (app⟶s (red⟶s (red⟶w ()) xY1Y2→Z1Z2) xY1Y2→Z1Z3) R
SI-Lemma0 (app Y1 Y2) (app Z1 Z2) (app⟶s Y1→Z1 Y2→Z2) (app⟶s var⟶s xY1Y2→Z1Z3) R
  = SI-Lemma0 Y2 Z2 Y2→Z2 {!  !} {!  !} -- these are provable independently, but need to update Z2...
-- SI-Lemma0 (app Y1 Y2) Z (red⟶s {s = s} W Y1Y2→Z) xY1Y2→Z R = {!  !}
-- strategy: again use Y2 
SI-Lemma0 (app Y1 Y2) Z (red⟶s {s = s} W Y1Y2→Z) (red⟶s (appL⟶w (red⟶w ())) xY1Y2→Z) R
SI-Lemma0 (app Y1 Y2) (app Z1 Z2) (red⟶s {s = s} W Y1Y2→Z) (app⟶s (red⟶s (red⟶w ()) xY1Y2→Z) xY1Y2→Z₁) R
SI-Lemma0 (app Y1 Y2) (app Z1 Z2) (red⟶s {s = Y3} Y1Y2→Y3 Y3→xZ2) (app⟶s var⟶s Y1Y2→Z2) (app⟶s R1 (red⟶s (red⟶w ()) R2))
  -- Below, should Use that o ∉ Y1, per R1 
SI-Lemma0 (app Y1 Y2) (app Z1 Z2) (red⟶s {s = Y3} Y1Y2→Y3 Y3→xZ2) (app⟶s var⟶s (red⟶s W Y1Y2→Z2)) (app⟶s R1 var⟶s) 
  with ⟶w-unique-tgt Y1Y2→Y3 W | W 
SI-Lemma0 (app Y1 .(var o)) (app .(var o) Z2) (red⟶s {s = Y3} Y1Y2→Y3 Y3→xZ2) (app⟶s var⟶s (red⟶s W Y1Y2→Z2)) (app⟶s (red⟶s (red⟶w (redex refl)) R1) var⟶s) | refl | red⟶w (redex {s = r} refl) = SI-Lemma0 Y3 (app (var o) Z2) Y3→xZ2 (app⟶s var⟶s Y1Y2→Z2) {! r  !}
SI-Lemma0 (app Y1 .(var o)) (app .(var o) Z2) (red⟶s {s = Y3} Y1Y2→Y3 Y3→xZ2) (app⟶s var⟶s (red⟶s W Y1Y2→Z2)) (app⟶s (red⟶s (appL⟶w (red⟶w ())) R1) var⟶s) | refl | red⟶w (redex refl)
... | refl | appL⟶w {t = t} w = SI-Lemma0 (app t (var o)) (app (var o) Z2) Y3→xZ2 (app⟶s var⟶s Y1Y2→Z2) (app⟶s {! !} var⟶s) -- Y1 is still closed
-- ... | refl | w = SI-Lemma0 Y3 (app (var o) Z2) Y3→xZ2 (app⟶s var⟶s Y1Y2→Z2) {!  !} -- Y1 is closed here 
SI-Lemma0 (app Y1 Y2) (app Z1 Z2) (red⟶s {s = Y3} Y1Y2→Y3 Y3→xZ2) (app⟶s var⟶s (app⟶s Y1Y2→Z2 (red⟶s (red⟶w ()) Y1Y2→Z3))) (app⟶s R1 var⟶s)
SI-Lemma0 (app Y1 Y2) (app Z1 Z2) (red⟶s {s = Y3} Y1Y2→Y3 Y3→xZ2) (app⟶s var⟶s (app⟶s Y1Y2→Z2 var⟶s)) (app⟶s R1 var⟶s) = {! !}  -- Y1 still closed 
SI-Lemma0 (app Y1 Y2) (app Z1 Z2) (red⟶s {s = Y3} Y1Y2→Y3 Y3→xZ2) (app⟶s var⟶s Y1Y2→Z2) (red⟶s {s = t} (appL⟶w W) R) = {! !}
--   with ⟶w-unique-tgt W (appL⟶w (map⟶w i (bind⟶w (io var SI) Y1Y2→Y3)))
-- SI-Lemma0 (app Y1 Y2) (app .(var o) Z2) (red⟶s {s = Y3} Y1Y2→Y3 Y3→xZ2) (app⟶s var⟶s (red⟶s Y1Y2→s Y1Y2→Z2)) (red⟶s W R) | refl 
--   with ⟶w-unique-tgt Y1Y2→Y3 Y1Y2→s 
-- ... | refl = SI-Lemma0 Y3 (app (var o) Z2) Y3→xZ2 (app⟶s var⟶s Y1Y2→Z2) (⟶s!⟶s R (red⟶s Y1Y2→Y3 refl⟶s))
-- SI-Lemma0 (app Y1 Y2) (app .(var o) (app Z1 Z2)) (red⟶s {s = Y3} Y1Y2→Y3 Y3→xZ2) (app⟶s var⟶s (app⟶s Y1Y2→Z2 Y1Y2→Z3)) (red⟶s W R) | refl 
--   = SI-Lemma0 Y3 (app Z1 Z2) {!  !} {!   !} (⟶s!⟶s R (red⟶s Y1Y2→Y3 refl⟶s)) 
-- ... | refl = SI-Lemma0 Y3 (app (var o) Z2) Y3→xZ2 {!  !} (⟶s!⟶s R (red⟶s Y1Y2→Y3 refl⟶s))
--   with ⟶s\⟶w Y1Y2→Z2 Y1Y2→Y3 
-- ... | u ,, εʳ , Z2→u = SI-Lemma0 Y3 (app (var o) Z2) Y3→xZ2 (app⟶s var⟶s Z2→u) (⟶s!⟶s R (red⟶s Y1Y2→Y3 refl⟶s))
-- ... | u ,, axʳ W' , Z2→u = SI-Lemma0 Y3 (app (var o) u) {!  !} (app⟶s var⟶s Z2→u) (⟶s!⟶s R (red⟶s Y1Y2→Y3 refl⟶s))
-- = SI-Lemma0 Y3 (app (var o) Z2) Y3→xZ2 {!  !} {!  !}
-}

{-
SI-Lemma0 Y Z Y→Z (red⟶s (appL⟶w (red⟶w ())) xY→Z) R
SI-Lemma0 Y Z Y→Z (app⟶s (red⟶s (red⟶w ()) xY→Z) xY→Z₁) R
SI-Lemma0 (var x) (app (var o) Z) (red⟶s (red⟶w ()) Y→xZ) (app⟶s var⟶s xY→Z) R
SI-Lemma0 (abs Y0) (app (var o) Z) (red⟶s (red⟶w ()) Y→xZ) (app⟶s var⟶s xY→Z) R
SI-Lemma0 (app Y1 Y2) (app (var o) Z) (app⟶s Y1→x Y2→Z) (app⟶s var⟶s Y1Y2→Z) R 
  = SI-Lemma0 Y2 {!  !} {!  !} {!  !} {!  !}
-- SI-Lemma0 (app Y1 Y2) (app (var o) Z) (app⟶s var⟶s Y2→Z) (app⟶s var⟶s Y1Y2→Z) R 
--   = SI-Lemma0 Y2 Z Y2→Z Y1Y2→Z (xY[SI]→Y Y2 R)
-- SI-Lemma0 (app Y1 Y2) (app (var o) Z) (app⟶s (red⟶s {s = s} x Y1→x) Y2→Z) (app⟶s var⟶s Y1Y2→Z) R 
--   = {!   !}

SI-Lemma0 (app Y1 Y2) (app (var o) Z) (red⟶s {s = s} (red⟶w (redex {s = r} refl)) Y→xZ) (app⟶s var⟶s xY→Z) R = {!  !}
SI-Lemma0 (app Y1 Y2) (app (var o) Z) (red⟶s {s = s} (appL⟶w W) Y→xZ) (app⟶s var⟶s xY→Z) R = {! !}
-}
{-
SI-Lemma1-aux : ∀ {X} (Y Z : Λ (↑ X)) → Y ⟶s Z → app (var o) Y ⟶s Z
                  → ¬ (app (Λ→i (Y [ SI ]ₒ)) (var o) ⟶s Z)
SI-Lemma1-aux (var x) (var .x) var⟶s (red⟶s (appL⟶w (red⟶w ())) xY→Z) R
SI-Lemma1-aux (abs r1) (abs r2) (abs⟶s Y→Z) (red⟶s (appL⟶w (red⟶w ())) xY→Z) R
SI-Lemma1-aux (app s1 s2) (app t1 t2) (app⟶s Y→Z Y→Z₁) (red⟶s (appL⟶w (red⟶w ())) xY→Z) R
SI-Lemma1-aux (app s1 s2) (app t1 t2) (app⟶s Y→Z Y→Z₁) (app⟶s (red⟶s (red⟶w ()) xY→Z) xY→Z₁) R
SI-Lemma1-aux (app X₀ Y₀) (app .(var o) Y₁) (app⟶s X₀→x Y₀→Y₁) (app⟶s var⟶s X₀Y₀→Y₁) (app⟶s R (red⟶s (red⟶w ()) R₁))
SI-Lemma1-aux (app X₀ Y₀) (app .(var o) Y₁) (app⟶s X₀→x Y₀→Y₁) (app⟶s var⟶s X₀Y₀→Y₁) R
 = {!   !}
-}
{- 
X0 →s x implies X0 →w x so R must start with X0 →w x, then delta reduces to that too.
-}
-- SI-Lemma1-aux (app X₀ Y₀) (app .(var o) .(var o)) (app⟶s X₀→x Y₀→Y₁) (app⟶s var⟶s X₀Y₀→Y₁) (app⟶s R var⟶s)
--   = {! R   !} -- this case is impossible; if X0 --> x, then X0Y0 -/-> x
-- SI-Lemma1-aux (app X₀ Y₀) (app .(var o) Y₁) (app⟶s X₀→x Y₀→Y₁) (app⟶s var⟶s X₀Y₀→Y₁) (red⟶s {s = s} W R)
-- = {!   !}
-- SI-Lemma1-aux (app X₀ Y₀) (app .(var o) Y₁) (app⟶s X₀→x Y₀→Y₁) (app⟶s var⟶s (red⟶s x X₀Y₀→Y₁)) R = {!   !}
-- SI-Lemma1-aux (app X₀ Y₀) (app .(var o) .(app _ _)) (app⟶s X₀→x Y₀→Y₁) (app⟶s var⟶s (app⟶s X₀Y₀→Y₁ X₀Y₀→Y₂)) R = {!   !}
  -- = SI-Lemma1-aux Y₀ Y₁ Y₀→Y₁ {!   !} {!   !}
-- SI-Lemma1-aux Y₀ Z (red⟶s {s = Y₁} Y₀→Y₁ Y₁→Z) (red⟶s (appL⟶w (red⟶w ())) xY₀→Z) R
-- SI-Lemma1-aux Y₀ .(app _ _) (red⟶s {s = Y₁} Y₀→Y₁ Y₁→Z) (app⟶s (red⟶s (red⟶w ()) xY₀→Z) xY₀→Z₁) R
-- SI-Lemma1-aux Y₀ (app (var o) Y₁) (red⟶s {s = Z} Y₀→Z Z→xY₁) (app⟶s var⟶s Y₀→Y₁) R
--   with ⟶s\⟶w Y₀→Y₁ Y₀→Z
-- ... | c = {!   !}
-- ... | u ,, axʳ Y2→u , Y1→u = SI-Lemma1-aux Y₁ (app (var o) u) (⟶s!⟶s Y₁→xY₂ (app⟶s var⟶s (red⟶s Y2→u refl⟶s ) ) ) (app⟶s var⟶s Y1→u ) {!   !}
-- ... | .Y₂ ,, εʳ , Y1→u = SI-Lemma1-aux Y₁ (app (var o) Y₂) Y₁→xY₂ (app⟶s var⟶s Y1→u ) {!   !}
  -- = SI-Lemma1-aux Y₁ (app (var o) Y₂) Y₁→xY₂ (app⟶s var⟶s {!   !} ) {!   !}

-- We first prove that there is no fpc Y such that Yδ ⟶β Y
-- SI-Lemma1 : ∀ {X} (Y : Λ (↑ X)) → Y ∈ FPCx → ¬ (app (Λ→i (Y [ SI ]ₒ)) (var o) ⟶s Y)
-- SI-Lemma1 Y Y∈FPCx R with Y∈FPCx
-- ... | (Z ,, Y→βZ , xY→βZ) 
--   with ⟶β⋆⊆⟶s  Y→βZ 
--      | ⟶β⋆⊆⟶s xY→βZ
-- ... | Y→sZ | xY→sZ = {!  !}
-- ... | Y→sZ | xY→sZ = SI-Lemma1-aux Y Z Y→sZ xY→sZ (⟶s!⟶s R Y→sZ)

