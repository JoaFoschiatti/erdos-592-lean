import OfertasK

/-!
# De las ofertas de los tres programas a una coordinación

La misma lista de órdenes se usa en las tres parejas. Cada lenguaje
inicial corresponde a las dos alturas libres antes del cuerpo.
-/
namespace Particion592.Nucleo
open Reflejo Verificador
variable {A : Mundo} {S : Asocia} {H : Horario} {p : Papel} {x : Oferta}
    {a b : Actor} {w : List Nat} {r s t : Nat}

def Plano (A : Mundo) (r s t : Nat) :=
  ∃ H : Horario, H.all Orden.valida ∧ H.length ≤ 17 ∧
  ∀ w, ternaria w → A.acepta r w → A.acepta s w → A.acepta t w →
    tres (programa H 0 1 2) w

theorem proyeccion (z : Muerto A) (u : Fiel A S)
    (e : H.all Orden.valida) (q : S (guion H false p 1) x)
    (j : ∀ y, cinta 0 1 2 p y = trazar a b y)
    (hw : ternaria w) (h : A.acepta x.dos w) :
    Reflejo.acepta (programa H 0 1 2) w a b p := by
  let l := [4,4]++w++[4,4]
  have g := oferta_lee z u q (.dos w hw h)
  have d : Distintos 0 1 2 := ⟨by decide,by decide,by decide⟩
  exact ⟨cinta 0 1 2 p l,by rw [j]; exact ⟨turnos _ _ _,datos _ _ _⟩,realiza d e p g⟩

theorem tres_ofertas {x y z : Oferta} (v : Muerto A) (u : Fiel A S)
    (e : H.all Orden.valida) (l : H.length≤17)
    (a : S (guion H false .activo 1) x) (b : S (guion H false .primero 1) y)
    (c : S (guion H false .segundo 1) z) :
    Plano A x.dos y.dos z.dos :=
  ⟨H,e,l,fun _ hw h1 h2 h3 =>
    ⟨proyeccion v u e a (fun _ => rfl) hw h1,proyeccion v u e b (fun _ => rfl) hw h2,
      proyeccion v u e c (fun _ => rfl) hw h3⟩⟩

theorem Plano.cubre (p : Plano A r s t) (v : ternaria w)
    (a : A.acepta r w) (b : A.acepta s w) (c : A.acepta t w) :
    Cubre 15 w := by
  obtain ⟨h,e,l,k⟩ := p
  exact ⟨_,bien e 0 1 2,by rw [ordenes];omega,.inl (k _ v a b c)⟩

end Particion592.Nucleo
#print axioms Particion592.Nucleo.tres_ofertas
