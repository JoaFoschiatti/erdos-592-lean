import LeerEspejoK
import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg17extra : Nat := tomaNumero% "datos/P7-17.extra"
noncomputable def pg17M : Mundo := presenta baseL 17 pg17extra

private noncomputable def pg17G : Grupo := tomaGrupo% "datos/P7-17.serie"
private theorem pg17Gf0 : pg17G.t.bien pg17M.n pg17M.w := by decide +kernel
private theorem pg17Gf1 : buscar pg17M pg17G.b pg17G.mascara pg17G.t.a pg17G.d.a pg17G.a := by decide +kernel
private theorem pg17Gf2 : buscar pg17M pg17G.b pg17G.mascara pg17G.t.b pg17G.d.b pg17G.l := by decide +kernel
private theorem pg17Gf3 : buscar pg17M pg17G.b pg17G.mascara pg17G.t.c pg17G.d.c pg17G.c := by decide +kernel
private theorem pg17Gf4 : enlaza pg17M pg17G.t pg17G.d 1 pg17G.u := by decide +kernel
private theorem pg17Gf5 : enlaza pg17M pg17G.t pg17G.d 2 pg17G.v := by decide +kernel
private theorem pg17Gf6 : enlaza pg17M pg17G.t pg17G.d 3 pg17G.w := by decide +kernel
private theorem reglaspg17G : Reglas pg17M pg17G :=
  ⟨pg17Gf0,pg17Gf1,pg17Gf2,pg17Gf3,pg17Gf4,pg17Gf5,pg17Gf6⟩

private noncomputable def pg17F : Placa := tomaPlaca% "datos/P7-17.placa"
private theorem pg17Ff0 : pg17F.normal := by decide +kernel
private theorem pg17Ff1 : sinLetras pg17F.n pg17F.nodos := by decide +kernel
private theorem pg17Ff2 : pg17F.giros := by decide +kernel
private theorem pg17Ff3 : seguidas pg17F.m pg17F.nodos pg17F.cola pg17F.reforzar := by decide +kernel
private theorem pg17Ff4 : presenteEn pg17F.n pg17F.nodos pg17F.pago pg17F.acierto := by decide +kernel
private theorem pg17Ff5 : presenteEn pg17F.n pg17F.nodos pg17F.falta pg17F.fallo := by decide +kernel
private theorem pg17Ff6 : buscar pg17M pg17G.b pg17G.mascara pg17F.idiomas pg17F.destinos pg17F.busqueda := by decide +kernel
private theorem pg17Ff7 : saltos pg17M pg17F.n pg17F.nodos pg17F.falta pg17F.idiomas pg17F.destinos := by decide +kernel
private theorem pg17Ff8 : bordes pg17M.n pg17F.n pg17G.t pg17F.nodos pg17F.pago pg17F.cola := by decide +kernel
private theorem pg17Ff9 : pg17F.publica := by decide +kernel
private theorem listapg17F : Lista pg17M pg17G pg17F :=
  ⟨pg17Ff0,pg17Ff1,pg17Ff2,pg17Ff3,pg17Ff4,pg17Ff5,pg17Ff6,pg17Ff7,pg17Ff8,pg17Ff9⟩

private noncomputable def pg17T : TablaProducto := tomaProducto% "datos/P7-17.prod"
private theorem pg17Tf0 : pg17M.w=28 := by decide +kernel
private theorem pg17Tf1 : acaba pg17M.n pg17T.t := by decide +kernel
private theorem pg17Tf2 : registro pg17M.m pg17T.inicio.cant pg17T.t pg17T.inicio.datos := by decide +kernel
private theorem pg17Tf3 : indica pg17M.m pg17T.lista pg17T.inicio.control := by decide +kernel
private theorem pg17Tf4 : carga pg17M.m pg17T.lista pg17T.t pg17T.v pg17T.completar := by decide +kernel
private theorem pg17Tf5 : buscar pg17M pg17T.b pg17T.mascara pg17T.t.a pg17T.d.x pg17T.da := by decide +kernel
private theorem pg17Tf6 : buscar pg17M pg17T.b pg17T.mascara pg17T.t.b pg17T.d.y pg17T.db := by decide +kernel
private theorem pg17Tf7 : enLetra pg17M pg17T.t pg17T.d 1 pg17T.uno := by decide +kernel
private theorem pg17Tf8 : enLetra pg17M pg17T.t pg17T.d 2 pg17T.dos := by decide +kernel
private theorem pg17Tf9 : enLetra pg17M pg17T.t pg17T.d 3 pg17T.tres := by decide +kernel
private theorem pg17Tf10 : porTres pg17M pg17T.t pg17T.v pg17T.d pg17T.separador := by decide +kernel
private theorem prodpg17T : Probada pg17M pg17T :=
  ⟨pg17Tf0,pg17Tf1,pg17Tf2,pg17Tf3,pg17Tf4,pg17Tf5,pg17Tf6,pg17Tf7,pg17Tf8,pg17Tf9,pg17Tf10⟩

private noncomputable def pg17Z : Pliego := tomaPliego% "datos/P7-17.esp"
private theorem pg17If0 : cumpleCero pg17M.n pg17Z.x pg17Z.valor := by decide +kernel
private theorem pg17If1 : buscar pg17M 17 pg17G.mascara pg17Z.x.pred pg17Z.x.bruto pg17Z.x.direcciones := by decide +kernel
private theorem pg17If2 : verificarArco pg17M pg17Z.x pg17Z.y pg17Z.valor 1 pg17Z.d.a := by decide +kernel
private theorem pg17If3 : verificarArco pg17M pg17Z.x pg17Z.y pg17Z.valor 2 pg17Z.d.b := by decide +kernel
private theorem pg17If4 : verificarArco pg17M pg17Z.x pg17Z.y pg17Z.valor 3 pg17Z.d.c := by decide +kernel
private theorem pg17I : Movimientos pg17M 17 pg17G.mascara pg17Z.x pg17Z.y pg17Z.valor pg17Z.d :=
  ⟨pg17If0,pg17If1,pg17If2,pg17If3,pg17If4⟩
private theorem pg17Df0 : cumpleCero pg17M.n pg17Z.y pg17Z.valor := by decide +kernel
private theorem pg17Df1 : buscar pg17M 17 pg17G.mascara pg17Z.y.pred pg17Z.y.bruto pg17Z.y.direcciones := by decide +kernel
private theorem pg17Df2 : verificarArco pg17M pg17Z.y pg17Z.x pg17Z.valor 1 pg17Z.e.a := by decide +kernel
private theorem pg17Df3 : verificarArco pg17M pg17Z.y pg17Z.x pg17Z.valor 2 pg17Z.e.b := by decide +kernel
private theorem pg17Df4 : verificarArco pg17M pg17Z.y pg17Z.x pg17Z.valor 3 pg17Z.e.c := by decide +kernel
private theorem pg17D : Movimientos pg17M 17 pg17G.mascara pg17Z.y pg17Z.x pg17Z.valor pg17Z.e :=
  ⟨pg17Df0,pg17Df1,pg17Df2,pg17Df3,pg17Df4⟩

private theorem pg17par : sincronas pg17Z.d pg17Z.e := by decide +kernel
private theorem pg17letras : muestraE pg17M pg17Z.x pg17Z.y pg17Z.lenguas := by decide +kernel

private noncomputable def pg17espejos := pg17Z.lenguas
private theorem pg17gira {A : Mundo} (h : Coinciden pg17M A 17) :
    pg17espejos.fiel A :=
  pliego_bien (p:=pg17Z) pg17I pg17D (by decide +kernel) (by decide +kernel)
    pg17par pg17letras h

private noncomputable def pg17Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-17-0.ped"
private theorem okpg17Y0 : pg17Y0.todas
    (Testigo.ver columnas pg17F.carta pg17T.inicio pg17espejos) := by decide +kernel

private noncomputable def pg17Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-17-1.ped"
private theorem okpg17Y1 : pg17Y1.todas
    (Testigo.ver columnas pg17F.carta pg17T.inicio pg17espejos) := by decide +kernel

private noncomputable def pg17Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-17-2.ped"
private theorem okpg17Y2 : pg17Y2.todas
    (Testigo.ver columnas pg17F.carta pg17T.inicio pg17espejos) := by decide +kernel

private noncomputable def pg17Y3 : Coleccion Testigo := tomaTestigos% "datos/P7-17-3.ped"
private theorem okpg17Y3 : pg17Y3.todas
    (Testigo.ver columnas pg17F.carta pg17T.inicio pg17espejos) := by decide +kernel

noncomputable def pg17Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg17Y0) (bancoP pg17Y1)) (Coleccion.rama (bancoP pg17Y2) (bancoP pg17Y3)))

theorem pg17Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg17M A 17) :
    Acredita (Excepcion A columnas) pg17Banco := by
  have a := listapg17F.menu reglaspg17G (M:=A) h
  have u := prodpg17T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (pg17gira h) okpg17Y0) (aceptaP z a u (pg17gira h) okpg17Y1)) (acreditar (aceptaP z a u (pg17gira h) okpg17Y2) (aceptaP z a u (pg17gira h) okpg17Y3)))

#print axioms pg17Verificado

end Particion592.Nucleo.Caso7
