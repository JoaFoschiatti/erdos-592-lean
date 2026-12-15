import GuionK
import TernasK

/-!
# Lenguajes que garantizan una lectura

Una oferta describe cinco familias de palabras físicas. La palabra
vacía y el singleton [4] se indican por dos bits. Para la terminación
[4,4] se da un lenguaje regular sobre 1,2,3. Dos lenguajes más permiten
anteponer uno o dos cuatros a ese último formato.
-/
namespace Particion592.Nucleo
open Reflejo Verificador

structure Oferta where
  vacia : Bool
  corta : Bool
  cuerpo : Nat
  una : Nat
  dos : Nat

inductive Ofrece (A : Mundo) (x : Oferta) : List Nat → Prop where
  | vacia : x.vacia → Ofrece A x []
  | corta : x.corta → Ofrece A x [4]
  | cuerpo (w : List Nat) : ternaria w → A.acepta x.cuerpo w → Ofrece A x (w++[4,4])
  | una (w : List Nat) : ternaria w → A.acepta x.una w → Ofrece A x (4::(w++[4,4]))
  | dos (w : List Nat) : ternaria w → A.acepta x.dos w → Ofrece A x (4::4::(w++[4,4]))

def Muerto (A : Mundo) := ∀ w : List Nat, ternaria w → A.acepta 0 w=false

/-- El 4 siempre alcanza la cota. Para las alturas que también la
alcanzan se usa la misma disyunción. -/
structure Reparte (A : Mundo) (x a b : Oferta) : Prop where
  no : x.vacia = false
  una : x.corta → a.vacia=true ∨ b.vacia=true
  dos : x.cuerpo.testBit 0 → a.corta=true ∨ b.corta=true
  mas : Union A (negado x.una) a.cuerpo b.cuerpo
  dosMas : Union A (negado x.dos) a.una b.una

variable {A : Mundo} {x y a b : Oferta} {h c : Nat} {s t w : List Nat}

theorem disyuntiva {x a b : Nat} (u : Union A (negado x) a b)
    (p : ternaria w) (q : A.acepta x w) : A.acepta a w ∨ A.acepta b w := by
  have r := u w p
  simpa only [Vale,complementario,q,Bool.not_true,Bool.false_eq_true,false_or] using r

theorem romper (e : ternaria (h::w)) : (0<h ∧ h≤3) ∧ ternaria w :=
  ⟨e _ List.mem_cons_self, fun _ g => e _ (List.mem_cons_of_mem _ g)⟩

theorem reparte (k : Reparte A x a b) (o : Ofrece A x s) :
    (∃ w, s=4::w ∧ (Ofrece A a w ∨ Ofrece A b w)) ∨
    (∃ h w, s=h::(w++[4,4]) ∧ (0<h ∧ h≤3) ∧ ternaria w ∧ A.acepta (A.salto x.cuerpo h) w) := by
  cases o with
  | vacia e => rw [k.no] at e;contradiction
  | corta e => exact .inl ⟨[],rfl,(k.una e).imp Ofrece.vacia Ofrece.vacia⟩
  | cuerpo w ok e =>
    cases w with
    | nil => exact .inl ⟨[4],rfl,(k.dos e).imp Ofrece.corta Ofrece.corta⟩
    | cons h w => exact .inr ⟨h,w,rfl,(romper ok).1,(romper ok).2,e⟩
  | una w ok e => exact .inl ⟨_,rfl,(disyuntiva k.mas ok e).imp
      (Ofrece.cuerpo w ok) (Ofrece.cuerpo w ok)⟩
  | dos w ok e => exact .inl ⟨_,rfl,(disyuntiva k.dosMas ok e).imp
      (Ofrece.una w ok) (Ofrece.una w ok)⟩

def Vuelta.interior (v : Vuelta) (h : Nat) :=
  v.baja ≤ h ∧ (v.exacta=true → h=v.baja) ∧ (h≤v.a ∨ v.exacta=true)

def Vuelta.destino (v : Vuelta) (x f : Oferta) (h : Nat) :=
  if v.baja ≤ h ∧ (v.exacta=true → h=v.baja) ∧ (h≤v.a ∨ v.exacta=true)
  then if v.falla h then f.cuerpo else x.una
  else 0

abbrev Asocia := Guion → Oferta → Prop

inductive ValeGuion (A : Mundo) (S : Asocia) (x : Oferta) : Guion → Prop where
  | fin : x.corta=false → x.cuerpo=0 → x.una=0 → x.dos=0 → ValeGuion A S x .fin
  | fija {c : Nat} {t : Guion} (y : Oferta) : Reparte A x y y →
      (∀ h, 0<h → h≤3 → A.salto x.cuerpo h=if h=c then x.una else 0) →
      S t y → ValeGuion A S x (.fija c t)
  | giro {v : Vuelta} {t : Guion} (r f y : Oferta) :
      v.a≤4 → v.baja≤4 →
      Reparte A x r (if v.cierra then y else r) →
      (∀ h, 0<h → h≤3 → A.salto x.cuerpo h=v.destino x f h) →
      S (.giro (v.otra false) t) r → S (.giro (v.otra v.p) t) f → S t y →
      ValeGuion A S x (.giro v t)

def Fiel (A : Mundo) (S : Asocia) :=
  ∀ {t x}, S t x → ValeGuion A S x t

variable {S : Asocia} {v : Vuelta} {l : Guion}

private theorem solo_fin (m : Muerto A) (o : Ofrece A x s)
    (p : x.corta=false) (q : x.cuerpo=0) (r : x.una=0) (t : x.dos=0) : s=[] := by
  cases o with
  | vacia => rfl
  | corta h => rw [p] at h;contradiction
  | cuerpo w ok h => rw [q,m w ok] at h;contradiction
  | una w ok h => rw [r,m w ok] at h;contradiction
  | dos w ok h => rw [t,m w ok] at h;contradiction

private theorem terminado {r y : Oferta}
    (valor : v.admite h) (e : v.falla h=false)
    (g : Ofrece A r t ∨ Ofrece A (if v.cierra then y else r) t)
    (der : S (.giro (v.otra false) l) r) (cola : S l y)
    (ih : ∀ {z u}, S z u → Ofrece A u t → Lee z t) :
    Lee (.giro v l) (h::t) := by
  have sig (a : Ofrece A r t) : Lee (.giro v l) (h::t) := by
    apply Lee.mas valor
    rw [e]
    exact ih der a
  rcases g with a|b
  · exact sig a
  split at b
  · exact .ultimo valor ‹_› e (ih cola b)
  exact sig b

theorem oferta_lee (z : Muerto A) (m : Fiel A S) (a : S l x)
    (o : Ofrece A x s) : Lee l s := by
  induction s generalizing x l with
  | nil =>
    cases m a with
    | fin => exact .fin
    | fija _ e _ _ | giro _ _ _ _ _ e _ _ _ _ =>
      obtain ⟨_,u,_⟩|⟨_,_,u,_⟩ := reparte e o <;> cases u
  | cons h t ih =>
    cases m a with
    | fin p q r s => cases solo_fin z o p q r s
    | @fija c l y e f g =>
      rcases reparte e o with ⟨_,eq,d⟩|⟨k,w,eq,val,ok,d⟩
      · cases eq
        exact .fija (.inl rfl) (ih g (d.elim id id))
      cases eq
      rw [f _ val.1 val.2] at d
      split at d
      · next u =>
        have p := (disyuntiva e.mas ok d).elim id id
        exact .fija (.inr u) (ih g (.cuerpo _ ok p))
      rw [z _ ok] at d
      contradiction
    | @giro v l r f y ha hb k e der izq cola =>
      rcases reparte k o with ⟨_,eq,d⟩|⟨a,w,eq,val,ok,d⟩
      · cases eq
        have u : v.admite 4 := ⟨by decide,by decide,.inl rfl⟩
        have b : v.falla 4=false := by simp [Vuelta.falla,show ¬4<v.a by omega]
        exact terminado u b d der cola (fun h t => ih h t)
      cases eq
      rw [e _ val.1 val.2,Vuelta.destino] at d
      split at d
      · next hueco =>
        have u := show v.admite h from ⟨val.1,by omega,.inr hueco⟩
        split at d
        · next fallo =>
          apply Lee.mas u
          have t : v.falla h = v.p := by
            rw [fallo]
            exact (Bool.and_eq_true_iff.mp fallo).1.symm
          rw [t]
          exact ih izq (.cuerpo _ ok d)
        · next dato =>
          exact terminado u (Bool.not_eq_true _ |>.mp dato)
            ((disyuntiva k.mas ok d).imp (Ofrece.cuerpo _ ok) (Ofrece.cuerpo _ ok))
            der cola (fun g p => ih g p)
      rw [z _ ok] at d
      contradiction

end Particion592.Nucleo
#print axioms Particion592.Nucleo.oferta_lee
