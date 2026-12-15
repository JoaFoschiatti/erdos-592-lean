import LeerEspejoK
import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg19extra : Nat := tomaNumero% "datos/P7-19.extra"
noncomputable def pg19M : Mundo := presenta baseL 19 pg19extra

private noncomputable def pg19G : Grupo := tomaGrupo% "datos/P7-19.serie"
private theorem pg19Gf0 : pg19G.t.bien pg19M.n pg19M.w := by decide +kernel
private theorem pg19Gf1 : buscar pg19M pg19G.b pg19G.mascara pg19G.t.a pg19G.d.a pg19G.a := by decide +kernel
private theorem pg19Gf2 : buscar pg19M pg19G.b pg19G.mascara pg19G.t.b pg19G.d.b pg19G.l := by decide +kernel
private theorem pg19Gf3 : buscar pg19M pg19G.b pg19G.mascara pg19G.t.c pg19G.d.c pg19G.c := by decide +kernel
private theorem pg19Gf4 : enlaza pg19M pg19G.t pg19G.d 1 pg19G.u := by decide +kernel
private theorem pg19Gf5 : enlaza pg19M pg19G.t pg19G.d 2 pg19G.v := by decide +kernel
private theorem pg19Gf6 : enlaza pg19M pg19G.t pg19G.d 3 pg19G.w := by decide +kernel
private theorem reglaspg19G : Reglas pg19M pg19G :=
  ⟨pg19Gf0,pg19Gf1,pg19Gf2,pg19Gf3,pg19Gf4,pg19Gf5,pg19Gf6⟩

private noncomputable def pg19F : Placa := tomaPlaca% "datos/P7-19.placa"
private theorem pg19Ff0 : pg19F.normal := by decide +kernel
private theorem pg19Ff1 : sinLetras pg19F.n pg19F.nodos := by decide +kernel
private theorem pg19Ff2 : pg19F.giros := by decide +kernel
private theorem pg19Ff3 : seguidas pg19F.m pg19F.nodos pg19F.cola pg19F.reforzar := by decide +kernel
private theorem pg19Ff4 : presenteEn pg19F.n pg19F.nodos pg19F.pago pg19F.acierto := by decide +kernel
private theorem pg19Ff5 : presenteEn pg19F.n pg19F.nodos pg19F.falta pg19F.fallo := by decide +kernel
private theorem pg19Ff6 : buscar pg19M pg19G.b pg19G.mascara pg19F.idiomas pg19F.destinos pg19F.busqueda := by decide +kernel
private theorem pg19Ff7 : saltos pg19M pg19F.n pg19F.nodos pg19F.falta pg19F.idiomas pg19F.destinos := by decide +kernel
private theorem pg19Ff8 : bordes pg19M.n pg19F.n pg19G.t pg19F.nodos pg19F.pago pg19F.cola := by decide +kernel
private theorem pg19Ff9 : pg19F.publica := by decide +kernel
private theorem listapg19F : Lista pg19M pg19G pg19F :=
  ⟨pg19Ff0,pg19Ff1,pg19Ff2,pg19Ff3,pg19Ff4,pg19Ff5,pg19Ff6,pg19Ff7,pg19Ff8,pg19Ff9⟩

private noncomputable def pg19T : TablaProducto := tomaProducto% "datos/P7-19.prod"
private theorem pg19Tf0 : pg19M.w=28 := by decide +kernel
private theorem pg19Tf1 : acaba pg19M.n pg19T.t := by decide +kernel
private theorem pg19Tf2 : registro pg19M.m pg19T.inicio.cant pg19T.t pg19T.inicio.datos := by decide +kernel
private theorem pg19Tf3 : indica pg19M.m pg19T.lista pg19T.inicio.control := by decide +kernel
private theorem pg19Tf4 : carga pg19M.m pg19T.lista pg19T.t pg19T.v pg19T.completar := by decide +kernel
private theorem pg19Tf5 : buscar pg19M pg19T.b pg19T.mascara pg19T.t.a pg19T.d.x pg19T.da := by decide +kernel
private theorem pg19Tf6 : buscar pg19M pg19T.b pg19T.mascara pg19T.t.b pg19T.d.y pg19T.db := by decide +kernel
private theorem pg19Tf7 : enLetra pg19M pg19T.t pg19T.d 1 pg19T.uno := by decide +kernel
private theorem pg19Tf8 : enLetra pg19M pg19T.t pg19T.d 2 pg19T.dos := by decide +kernel
private theorem pg19Tf9 : enLetra pg19M pg19T.t pg19T.d 3 pg19T.tres := by decide +kernel
private theorem pg19Tf10 : porTres pg19M pg19T.t pg19T.v pg19T.d pg19T.separador := by decide +kernel
private theorem prodpg19T : Probada pg19M pg19T :=
  ⟨pg19Tf0,pg19Tf1,pg19Tf2,pg19Tf3,pg19Tf4,pg19Tf5,pg19Tf6,pg19Tf7,pg19Tf8,pg19Tf9,pg19Tf10⟩

private noncomputable def pg19Z : Pliego := tomaPliego% "datos/P7-19.esp"
private theorem pg19If0 : cumpleCero pg19M.n pg19Z.x pg19Z.valor := by decide +kernel
private theorem pg19If1 : buscar pg19M 19 pg19G.mascara pg19Z.x.pred pg19Z.x.bruto pg19Z.x.direcciones := by decide +kernel
private theorem pg19If2 : verificarArco pg19M pg19Z.x pg19Z.y pg19Z.valor 1 pg19Z.d.a := by decide +kernel
private theorem pg19If3 : verificarArco pg19M pg19Z.x pg19Z.y pg19Z.valor 2 pg19Z.d.b := by decide +kernel
private theorem pg19If4 : verificarArco pg19M pg19Z.x pg19Z.y pg19Z.valor 3 pg19Z.d.c := by decide +kernel
private theorem pg19I : Movimientos pg19M 19 pg19G.mascara pg19Z.x pg19Z.y pg19Z.valor pg19Z.d :=
  ⟨pg19If0,pg19If1,pg19If2,pg19If3,pg19If4⟩
private theorem pg19Df0 : cumpleCero pg19M.n pg19Z.y pg19Z.valor := by decide +kernel
private theorem pg19Df1 : buscar pg19M 19 pg19G.mascara pg19Z.y.pred pg19Z.y.bruto pg19Z.y.direcciones := by decide +kernel
private theorem pg19Df2 : verificarArco pg19M pg19Z.y pg19Z.x pg19Z.valor 1 pg19Z.e.a := by decide +kernel
private theorem pg19Df3 : verificarArco pg19M pg19Z.y pg19Z.x pg19Z.valor 2 pg19Z.e.b := by decide +kernel
private theorem pg19Df4 : verificarArco pg19M pg19Z.y pg19Z.x pg19Z.valor 3 pg19Z.e.c := by decide +kernel
private theorem pg19D : Movimientos pg19M 19 pg19G.mascara pg19Z.y pg19Z.x pg19Z.valor pg19Z.e :=
  ⟨pg19Df0,pg19Df1,pg19Df2,pg19Df3,pg19Df4⟩

private theorem pg19par : sincronas pg19Z.d pg19Z.e := by decide +kernel
private theorem pg19letras : muestraE pg19M pg19Z.x pg19Z.y pg19Z.lenguas := by decide +kernel

private noncomputable def pg19espejos := pg19Z.lenguas
private theorem pg19gira {A : Mundo} (h : Coinciden pg19M A 19) :
    pg19espejos.fiel A :=
  pliego_bien (p:=pg19Z) pg19I pg19D (by decide +kernel) (by decide +kernel)
    pg19par pg19letras h

private noncomputable def pg19Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-19-0.ped"
private theorem okpg19Y0 : pg19Y0.todas
    (Testigo.ver columnas pg19F.carta pg19T.inicio pg19espejos) := by decide +kernel

private noncomputable def pg19Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-19-1.ped"
private theorem okpg19Y1 : pg19Y1.todas
    (Testigo.ver columnas pg19F.carta pg19T.inicio pg19espejos) := by decide +kernel

private noncomputable def pg19Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-19-2.ped"
private theorem okpg19Y2 : pg19Y2.todas
    (Testigo.ver columnas pg19F.carta pg19T.inicio pg19espejos) := by decide +kernel

private noncomputable def pg19Y3 : Coleccion Testigo := tomaTestigos% "datos/P7-19-3.ped"
private theorem okpg19Y3 : pg19Y3.todas
    (Testigo.ver columnas pg19F.carta pg19T.inicio pg19espejos) := by decide +kernel

private noncomputable def pg19Y4 : Coleccion Testigo := tomaTestigos% "datos/P7-19-4.ped"
private theorem okpg19Y4 : pg19Y4.todas
    (Testigo.ver columnas pg19F.carta pg19T.inicio pg19espejos) := by decide +kernel

noncomputable def pg19Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg19Y0) (bancoP pg19Y1)) (Coleccion.rama (bancoP pg19Y2) (Coleccion.rama (bancoP pg19Y3) (bancoP pg19Y4))))

theorem pg19Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg19M A 19) :
    Acredita (Excepcion A columnas) pg19Banco := by
  have a := listapg19F.menu reglaspg19G (M:=A) h
  have u := prodpg19T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (pg19gira h) okpg19Y0) (aceptaP z a u (pg19gira h) okpg19Y1)) (acreditar (aceptaP z a u (pg19gira h) okpg19Y2) (acreditar (aceptaP z a u (pg19gira h) okpg19Y3) (aceptaP z a u (pg19gira h) okpg19Y4))))

#print axioms pg19Verificado

end Particion592.Nucleo.Caso7
