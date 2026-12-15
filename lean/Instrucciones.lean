import TresLecturas

/-!
# Programa de un par obtenido de las fases de un perfil

La traducción no usa nombres de archivo ni convenciones de texto.
Cada cota se almacena como un entero entre uno y cuatro y las dos
terminaciones aparecen explícitamente en la cinta.
-/
namespace Particion592.Verificador
open Reflejo

structure Techos where
  a : Nat
  b : Nat
  c : Nat
  deriving BEq, ReflBEq, LawfulBEq, Hashable, Inhabited, Repr

@[inline] def capar (v : Nat) := min 4 (max 1 v)

@[inline] def Techos.valor (p : Techos) (i : Actor) :=
  capar (if i=0 then p.a else if i=1 then p.b else p.c)

theorem Techos.acotado (p : Techos) (i : Actor) : 1 ≤ p.valor i ∧ p.valor i ≤ 4 := by
  unfold valor capar
  omega

inductive Receta where
  | fin
  | izq (p : Techos) (pasa : Bool) (sigue : Receta)
  | der (p : Techos) (pasa : Bool) (sigue : Receta)
  deriving Inhabited, Repr

def Receta.perfil : Receta → Perfil
  | .fin => .fin
  | .izq p h t => .izq p.valor h t.perfil
  | .der p h t => .der p.valor h t.perfil

theorem Receta.correcta (r : Receta) : r.perfil.valido := by
  induction r with
  | fin => exact trivial
  | izq p _ _ ih | der p _ _ ih => exact ⟨p.acotado,ih⟩

/-- En una instrucción activa, u y v son las dos exigencias pendientes
de alcanzar la cota en alguna acción de la fase actual. -/
inductive Regla where
  | activo (a b d o : Actor) (p : Techos) (g u v : Bool)
  | doble (d : Actor) (c : Nat)
  | espera (o : Actor) (c : Nat) (g : Bool)
  | final (a : Actor)
  deriving BEq, ReflBEq, LawfulBEq, Hashable, Inhabited, Repr

abbrev Plan := List Regla

def interpreta : Plan → Diario → Prop
  | [],t => t=[]
  | .final a::l,t => ∃ s, t=(a,4)::s ∧ interpreta l s
  | .doble d c::l,t => ∃ n s, t=(d,n)::s ∧ (n=4 ∨ n=c) ∧ interpreta l s
  | .espera o c g::l,t =>
    ∃ n s, t=(o,n)::s ∧ c≤n ∧ (g=true → n=4 ∨ n=c) ∧ interpreta l t
  | .activo a b d o p g u v::l,t =>
    ∃ z s, t=z++s ∧ Hasta d o a b z ∧ Activas p.valor g z ∧
      (u=true → alcanza p.valor d z) ∧ (v=true → alcanza p.valor o z) ∧ interpreta l s

def traduccion : Receta → Actor → Actor → Actor → Bool → Papel → Plan
  | .fin,a,_,_,_,.activo => [.final a]
  | .fin,a,_,_,_,.primero => [.final a]
  | .fin,_,_,_,_,.segundo => []
  | .izq p h t,a,b,c,g,.activo => .activo a b a b p g true h::traduccion t b c a h .primero
  | .izq p h t,a,b,c,_,.primero => .doble a (p.valor a)::traduccion t b c a h .segundo
  | .izq p h t,a,b,c,_,.segundo => .espera b (p.valor b) h::traduccion t b c a h .activo
  | .der p h t,a,b,c,g,.activo => .activo a b b a p g true h::traduccion t a c b h .primero
  | .der p h t,a,b,c,_,.primero => .espera a (p.valor a) h::traduccion t a c b h .activo
  | .der p h t,a,b,c,_,.segundo => .doble b (p.valor b)::traduccion t a c b h .segundo

theorem traduccion_fiel (r : Receta) (a b c : Actor) (g : Bool) (i : Papel) (l : Diario) :
    interpreta (traduccion r a b c g i) l ↔ lector r.perfil a b c g i l := by
  induction r generalizing a b c g i l with
  | fin =>
    cases i <;> simp [traduccion,Receta.perfil,lector,interpreta]
  | izq p h t ih | der p h t ih =>
    cases i <;> simp only [traduccion,Receta.perfil,lector,principal,Reflejo.doble,espera,
      interpreta,ih,true_implies]

end Particion592.Verificador
#print axioms Particion592.Verificador.traduccion_fiel
