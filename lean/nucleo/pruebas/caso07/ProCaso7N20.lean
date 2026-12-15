import LeerEspejoK
import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg20extra : Nat := tomaNumero% "datos/P7-20.extra"
noncomputable def pg20M : Mundo := presenta baseL 20 pg20extra

private noncomputable def pg20G : Grupo := tomaGrupo% "datos/P7-20.serie"
private theorem pg20Gf0 : pg20G.t.bien pg20M.n pg20M.w := by decide +kernel
private theorem pg20Gf1 : buscar pg20M pg20G.b pg20G.mascara pg20G.t.a pg20G.d.a pg20G.a := by decide +kernel
private theorem pg20Gf2 : buscar pg20M pg20G.b pg20G.mascara pg20G.t.b pg20G.d.b pg20G.l := by decide +kernel
private theorem pg20Gf3 : buscar pg20M pg20G.b pg20G.mascara pg20G.t.c pg20G.d.c pg20G.c := by decide +kernel
private theorem pg20Gf4 : enlaza pg20M pg20G.t pg20G.d 1 pg20G.u := by decide +kernel
private theorem pg20Gf5 : enlaza pg20M pg20G.t pg20G.d 2 pg20G.v := by decide +kernel
private theorem pg20Gf6 : enlaza pg20M pg20G.t pg20G.d 3 pg20G.w := by decide +kernel
private theorem reglaspg20G : Reglas pg20M pg20G :=
  ⟨pg20Gf0,pg20Gf1,pg20Gf2,pg20Gf3,pg20Gf4,pg20Gf5,pg20Gf6⟩

private noncomputable def pg20F : Placa := tomaPlaca% "datos/P7-20.placa"
private theorem pg20Ff0 : pg20F.normal := by decide +kernel
private theorem pg20Ff1 : sinLetras pg20F.n pg20F.nodos := by decide +kernel
private theorem pg20Ff2 : pg20F.giros := by decide +kernel
private theorem pg20Ff3 : seguidas pg20F.m pg20F.nodos pg20F.cola pg20F.reforzar := by decide +kernel
private theorem pg20Ff4 : presenteEn pg20F.n pg20F.nodos pg20F.pago pg20F.acierto := by decide +kernel
private theorem pg20Ff5 : presenteEn pg20F.n pg20F.nodos pg20F.falta pg20F.fallo := by decide +kernel
private theorem pg20Ff6 : buscar pg20M pg20G.b pg20G.mascara pg20F.idiomas pg20F.destinos pg20F.busqueda := by decide +kernel
private theorem pg20Ff7 : saltos pg20M pg20F.n pg20F.nodos pg20F.falta pg20F.idiomas pg20F.destinos := by decide +kernel
private theorem pg20Ff8 : bordes pg20M.n pg20F.n pg20G.t pg20F.nodos pg20F.pago pg20F.cola := by decide +kernel
private theorem pg20Ff9 : pg20F.publica := by decide +kernel
private theorem listapg20F : Lista pg20M pg20G pg20F :=
  ⟨pg20Ff0,pg20Ff1,pg20Ff2,pg20Ff3,pg20Ff4,pg20Ff5,pg20Ff6,pg20Ff7,pg20Ff8,pg20Ff9⟩

private noncomputable def pg20T : TablaProducto := tomaProducto% "datos/P7-20.prod"
private theorem pg20Tf0 : pg20M.w=28 := by decide +kernel
private theorem pg20Tf1 : acaba pg20M.n pg20T.t := by decide +kernel
private theorem pg20Tf2 : registro pg20M.m pg20T.inicio.cant pg20T.t pg20T.inicio.datos := by decide +kernel
private theorem pg20Tf3 : indica pg20M.m pg20T.lista pg20T.inicio.control := by decide +kernel
private theorem pg20Tf4 : carga pg20M.m pg20T.lista pg20T.t pg20T.v pg20T.completar := by decide +kernel
private theorem pg20Tf5 : buscar pg20M pg20T.b pg20T.mascara pg20T.t.a pg20T.d.x pg20T.da := by decide +kernel
private theorem pg20Tf6 : buscar pg20M pg20T.b pg20T.mascara pg20T.t.b pg20T.d.y pg20T.db := by decide +kernel
private theorem pg20Tf7 : enLetra pg20M pg20T.t pg20T.d 1 pg20T.uno := by decide +kernel
private theorem pg20Tf8 : enLetra pg20M pg20T.t pg20T.d 2 pg20T.dos := by decide +kernel
private theorem pg20Tf9 : enLetra pg20M pg20T.t pg20T.d 3 pg20T.tres := by decide +kernel
private theorem pg20Tf10 : porTres pg20M pg20T.t pg20T.v pg20T.d pg20T.separador := by decide +kernel
private theorem prodpg20T : Probada pg20M pg20T :=
  ⟨pg20Tf0,pg20Tf1,pg20Tf2,pg20Tf3,pg20Tf4,pg20Tf5,pg20Tf6,pg20Tf7,pg20Tf8,pg20Tf9,pg20Tf10⟩

private noncomputable def pg20Z : Pliego := tomaPliego% "datos/P7-20.esp"
private theorem pg20If0 : cumpleCero pg20M.n pg20Z.x pg20Z.valor := by decide +kernel
private theorem pg20If1 : buscar pg20M 20 pg20G.mascara pg20Z.x.pred pg20Z.x.bruto pg20Z.x.direcciones := by decide +kernel
private theorem pg20If2 : verificarArco pg20M pg20Z.x pg20Z.y pg20Z.valor 1 pg20Z.d.a := by decide +kernel
private theorem pg20If3 : verificarArco pg20M pg20Z.x pg20Z.y pg20Z.valor 2 pg20Z.d.b := by decide +kernel
private theorem pg20If4 : verificarArco pg20M pg20Z.x pg20Z.y pg20Z.valor 3 pg20Z.d.c := by decide +kernel
private theorem pg20I : Movimientos pg20M 20 pg20G.mascara pg20Z.x pg20Z.y pg20Z.valor pg20Z.d :=
  ⟨pg20If0,pg20If1,pg20If2,pg20If3,pg20If4⟩
private theorem pg20Df0 : cumpleCero pg20M.n pg20Z.y pg20Z.valor := by decide +kernel
private theorem pg20Df1 : buscar pg20M 20 pg20G.mascara pg20Z.y.pred pg20Z.y.bruto pg20Z.y.direcciones := by decide +kernel
private theorem pg20Df2 : verificarArco pg20M pg20Z.y pg20Z.x pg20Z.valor 1 pg20Z.e.a := by decide +kernel
private theorem pg20Df3 : verificarArco pg20M pg20Z.y pg20Z.x pg20Z.valor 2 pg20Z.e.b := by decide +kernel
private theorem pg20Df4 : verificarArco pg20M pg20Z.y pg20Z.x pg20Z.valor 3 pg20Z.e.c := by decide +kernel
private theorem pg20D : Movimientos pg20M 20 pg20G.mascara pg20Z.y pg20Z.x pg20Z.valor pg20Z.e :=
  ⟨pg20Df0,pg20Df1,pg20Df2,pg20Df3,pg20Df4⟩

private theorem pg20par : sincronas pg20Z.d pg20Z.e := by decide +kernel
private theorem pg20letras : muestraE pg20M pg20Z.x pg20Z.y pg20Z.lenguas := by decide +kernel

private noncomputable def pg20espejos := pg20Z.lenguas
private theorem pg20gira {A : Mundo} (h : Coinciden pg20M A 20) :
    pg20espejos.fiel A :=
  pliego_bien (p:=pg20Z) pg20I pg20D (by decide +kernel) (by decide +kernel)
    pg20par pg20letras h

private noncomputable def pg20Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-20-0.ped"
private theorem okpg20Y0 : pg20Y0.todas
    (Testigo.ver columnas pg20F.carta pg20T.inicio pg20espejos) := by decide +kernel

private noncomputable def pg20Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-20-1.ped"
private theorem okpg20Y1 : pg20Y1.todas
    (Testigo.ver columnas pg20F.carta pg20T.inicio pg20espejos) := by decide +kernel

private noncomputable def pg20Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-20-2.ped"
private theorem okpg20Y2 : pg20Y2.todas
    (Testigo.ver columnas pg20F.carta pg20T.inicio pg20espejos) := by decide +kernel

noncomputable def pg20Banco : Banco := (Coleccion.rama (bancoP pg20Y0) (Coleccion.rama (bancoP pg20Y1) (bancoP pg20Y2)))

theorem pg20Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg20M A 20) :
    Acredita (Excepcion A columnas) pg20Banco := by
  have a := listapg20F.menu reglaspg20G (M:=A) h
  have u := prodpg20T.correcta (M:=A) h z
  exact (acreditar (aceptaP z a u (pg20gira h) okpg20Y0) (acreditar (aceptaP z a u (pg20gira h) okpg20Y1) (aceptaP z a u (pg20gira h) okpg20Y2)))

#print axioms pg20Verificado

end Particion592.Nucleo.Caso7
