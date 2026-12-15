import FuentesK

/-!
# Certificados locales en un diccionario mayor

Un grupo consulta solamente el banco base y otro banco indicado en la
cabecera. Las demás transiciones pueden ser arbitrarias.
-/
namespace Particion592.Nucleo
variable {M A : Mundo} {G : Grupo} {H : Hipotesis} {B C : Banco} {b k : Nat}

structure Coinciden (A M : Mundo) (b : Nat) : Prop where
  dig : M.m=A.m
  ancho : M.w=A.w
  base : M.banco 0=A.banco 0
  aux : M.banco b=A.banco b

structure Amplia (A M : Mundo) (k : Nat) : Prop where
  dig : M.m=A.m
  ancho : M.w=A.w
  cumple : ∀ b, b≤k → M.banco b=A.banco b

theorem Amplia.en (p : Amplia A M k) (h : b≤k) : Coinciden A M b :=
  ⟨p.dig,p.ancho,p.cumple 0 (Nat.zero_le k),p.cumple b h⟩

theorem Coinciden.tam (p : Coinciden A M b) : M.n=A.n := by rw [Mundo.n,p.dig];rfl

theorem Coinciden.cambio (p : Coinciden A M b) (q : Nat) :
    M.directorio b q=A.directorio b q := by
  simp only [Mundo.directorio,p.tam,p.base,p.aux,p.dig,p.ancho]

theorem Coinciden.busca (p : Coinciden A M b) {q s t : Nat} {r : Red}
    (e : buscar A b q s t r) : buscar M b q s t r := by
  simpa only [buscar,p.tam,p.ancho,p.cambio] using e

theorem Coinciden.une (p : Coinciden A M b) {t d : Terna} {x : Nat} {r : Red}
    (e : enlaza A t d x r) : enlaza M t d x r := by
  simpa only [enlaza,Terna.sig,destino,p.tam,p.ancho] using e

structure Certifica (A : Mundo) (G : Grupo) : Prop where
  ok : G.t.bien A.n A.w
  a : buscar A G.b G.mascara G.t.a G.d.a G.a
  b : buscar A G.b G.mascara G.t.b G.d.b G.l
  c : buscar A G.b G.mascara G.t.c G.d.c G.c
  u : enlaza A G.t G.d 1 G.u
  v : enlaza A G.t G.d 2 G.v
  w : enlaza A G.t G.d 3 G.w
  ex : exporta A G.k G.t G.p

theorem Certifica.ampliar (C : Certifica A G) (h : Coinciden A M G.b) :
    Serie M G.k G.p := by
  apply comprobadas G.a G.l G.c G.u G.v G.w _ (h.busca C.a) (h.busca C.b)
    (h.busca C.c) (h.une C.u) (h.une C.v) (h.une C.w)
  · simpa only [exporta,h.dig,h.tam] using C.ex
  simpa only [h.tam,h.ancho] using C.ok

def contenido : Banco → List Nat
  | .hoja c => [c]
  | .rama l r => contenido l ++ contenido r

theorem miembro (B : Banco) (i : Nat) : B.en i ∈ contenido B := by
  induction B generalizing i with
  | hoja => exact List.mem_cons_self
  | rama l r ih jh =>
    rw [Coleccion.en,contenido,List.mem_append]
    split
    · exact .inr (jh _)
    exact .inl (ih _)

theorem todo_miembro (u : Acredita H B) {x : Nat} (e : x∈contenido B) : Deducible H x := by
  induction B with
  | hoja y =>
    have z : x=y := List.mem_singleton.mp e
    subst y;exact u 0
  | rama l r ih jh =>
    rw [contenido,List.mem_append] at e
    rcases e with p|p
    · apply ih _ p
      intro i
      have a := u (2*i)
      rwa [Coleccion.en,Nat.testBit_zero,show 2*i%2=0 by omega,
        show (2*i) >>> 1=i by rw [Nat.shiftRight_eq_div_pow];simp] at a
    apply jh _ p
    intro i
    have a := u (2*i+1)
    rwa [Coleccion.en,Nat.testBit_zero,show (2*i+1)%2=1 by omega,
      show (2*i+1) >>> 1=i by rw [Nat.shiftRight_eq_div_pow,Nat.pow_one];omega] at a

theorem trasladar (u : Acredita H B) (e : contenido B=contenido C) : Acredita H C := by
  intro i
  apply todo_miembro u
  rw [e]
  exact miembro C i

end Particion592.Nucleo
#print axioms Particion592.Nucleo.Certifica.ampliar
#print axioms Particion592.Nucleo.trasladar
