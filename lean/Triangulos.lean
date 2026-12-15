import Pares
import Exclusion4
import Interpretacion
import Exclusion1
import Exclusion2
import Exclusion3

namespace Particion592.Cronologia

theorem sinRegistroPrimero (r : Registro primero) : False :=
  Caso1.imposible r.modelo

theorem sinRegistroSegundo (r : Registro segundo) : False :=
  Caso2.imposible r.modelo

theorem sinRegistroTercero (r : Registro tercero) : False :=
  Caso3.imposible r.modelo

#print axioms sinRegistroPrimero
#print axioms sinRegistroSegundo
#print axioms sinRegistroTercero

theorem noTrianguloPrimero {A B C : Vertice} (a : Azul primero A B) (b : Azul primero A C)
    (c : Azul primero B C) : False :=
  sin_triangulo sinRegistroPrimero a b c

theorem noTrianguloSegundo {A B C : Vertice} (a : Azul segundo A B) (b : Azul segundo A C)
    (c : Azul segundo B C) : False :=
  sin_triangulo sinRegistroSegundo a b c

theorem noTrianguloTercero {A B C : Vertice} (a : Azul tercero A B) (b : Azul tercero A C)
    (c : Azul tercero B C) : False :=
  sin_triangulo sinRegistroTercero a b c

theorem noTrianguloCuarto {A B C : Vertice} (a : Azul cuarto A B) (b : Azul cuarto A C)
    (c : Azul cuarto B C) : False :=
  sin_triangulo sinRegistroCuarto a b c

#print axioms noTrianguloPrimero
#print axioms noTrianguloSegundo
#print axioms noTrianguloTercero
#print axioms noTrianguloCuarto

end Particion592.Cronologia
